module

public import QS.Proofs.AlgFastBranchTangent
public import QS.Proofs.AlgFastBranchPlane
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Cotangent generation with one extra inverse square root.
The residue fixes the sign, so no additional direction occurs. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

def denom (X T Y : A) := (Y-4)*(1+T^2)*(1-X)^2

variable {χ : A →ₐ[ℂ] ℂ}

private theorem cancel {B : Type} [CommRing B] [Algebra ℂ B] {x : B}
    (h : 8*x = 0) : x = 0 :=
  (smul_eq_zero.mp (show (8:ℂ) • x = 0 by rw [Algebra.smul_def,map_ofNat,h])).resolve_left
    (by norm_num)

theorem span {X T A₁ B S Y C R : A}
    (h : Algebra.adjoin ℂ ({X,T,A₁,B,S,Y,C,R} : Set A) = ⊤)
    (he : denom X T Y*R^2 = 1)
    (h₀ : Ideal.span {X,T,A₁,B,S,Y,C} ≤ RingHom.ker χ) :
    RingHom.ker χ ≤ Ideal.span {X,T,A₁,B,S,Y,C} ⊔ (RingHom.ker χ)^2 := by
  let I := Ideal.span {X,T,A₁,B,S,Y,C} ⊔ (RingHom.ker χ)^2
  let q := Ideal.Quotient.mkₐ ℂ I
  let f := (Algebra.ofId ℂ (A ⧸ I)).comp χ
  have zero (u : A) (hu : u ∈ ({X,T,A₁,B,S,Y,C} : Set A)) :
      q u = 0 ∧ f u = 0 := by
    have e : χ u = 0 := h₀ (Ideal.subset_span hu)
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show Ideal.span {X,T,A₁,B,S,Y,C} ≤ I from le_sup_left) (Ideal.subset_span hu)),
      by rw [show f u = algebraMap ℂ _ (χ u) from rfl,e,map_zero]⟩
  have hr : q R = f R := by
    have hh : (q R - f R)^2 = 0 := by
      change (q R - algebraMap ℂ _ (χ R))^2 = 0
      rw [← q.commutes,← map_sub,← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((show (RingHom.ker χ)^2 ≤ I from le_sup_right)
          (Ideal.pow_mem_pow (show R-algebraMap ℂ A (χ R) ∈ RingHom.ker χ by
            rw [RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _) _))
    have hq := congrArg q he
    have hf := congrArg f he
    obtain ⟨qx,fx⟩ := zero X (by simp)
    obtain ⟨qt,ft⟩ := zero T (by simp)
    obtain ⟨qy,fy⟩ := zero Y (by simp)
    simp only [denom,map_mul,map_add,map_pow,map_one,map_ofNat,map_sub,qx,fx,qt,ft,qy,fy,
      zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,add_zero,sub_zero,mul_one,zero_sub] at hq hf
    apply sub_eq_zero.mp
    apply cancel
    linear_combination 4*f R*hq + (4*f R-8*q R)*hf + 16*f R*hh
  have same (u : A) : q u = f u := by
    have m : u ∈ Algebra.adjoin ℂ ({X,T,A₁,B,S,Y,C,R} : Set A) := by
      rw [h]; exact Algebra.mem_top
    induction m using Algebra.adjoin_induction with
    | mem u hu =>
      by_cases e : u = R
      · rw [e]; exact hr
      have g := zero u (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,e,
        or_false] using hu)
      exact g.1.trans g.2.symm
    | algebraMap c => rw [q.commutes,f.commutes]
    | add a b _ _ l r => rw [map_add,map_add,l,r]
    | mul a b _ _ l r => rw [map_mul,map_mul,l,r]
  intro u hu
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q u = 0
  rw [same,show f u = algebraMap ℂ _ (χ u) from rfl,show χ u = 0 from hu,map_zero]

def fixedPoint [Nontrivial A] [Algebra.FiniteType ℂ A] (χ : A →ₐ[ℂ] ℂ)
    (D : Derivation ℂ A A) (h : ∀ x, χ (D x) = 0) (hs : Two A) : Fixed A where
  D := D
  m := RingHom.ker χ
  stable := fun x _ => h x
  residue x := ⟨χ x,by rw [RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _⟩
  finite := by
    obtain ⟨_,hh⟩ := hs.bound (RingHom.ker χ) (fun x =>
      ⟨χ x,by rw [RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _⟩)
    exact fun n => (hh n).1

end
end QS.RankTransverse.V.Fast.Grading
