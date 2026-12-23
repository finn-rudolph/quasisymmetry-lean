module

public import QS.Proofs.AlgFastBranchSize
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! The quadratic jet bound from Noether normalization. Use two
coordinates vanishing at the point. Monomials in these coordinates
reduce to a square of side n on the n-th quotient. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Module MvPolynomial

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- A dimension bound on any affine chart of the orbit closure. -/
def Two (A : Type) [CommRing A] [Algebra ℂ A] : Prop :=
  ∀ n : ℕ, ∀ f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A, Function.Injective f → n ≤ 2

private theorem span_mul {S : Set A} (u : A) (h : ∀ x ∈ S, u*x ∈ S)
    {x : A} (hx : x ∈ Submodule.span ℂ S) : u*x ∈ Submodule.span ℂ S := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (h x hx)
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ ih jh => rw [mul_add]; exact add_mem ih jh
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

private theorem normalized {s : ℕ} (f : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A) (hf : f.Finite)
    (u v : A) (huv : ∀ i, ∃ c : ℂ, f (X i) = algebraMap ℂ A c + u ∨
      f (X i) = algebraMap ℂ A c + v) :
    ∃ E : Finset A, Submodule.span ℂ (Set.range fun t : E × ℕ × ℕ =>
      u^t.2.1*v^t.2.2*t.1.val) = ⊤ := by
  let := f.toRingHom.toAlgebra
  obtain ⟨E,hE⟩ := (Module.finite_def.mp (show Module.Finite (MvPolynomial (Fin s) ℂ) A from hf))
  let S := Set.range fun t : E × ℕ × ℕ => u^t.2.1*v^t.2.2*t.1.val
  let M := Submodule.span ℂ S
  have hu : ∀ x ∈ S, u*x ∈ S := by
    rintro _ ⟨⟨a,i,j⟩,rfl⟩
    exact ⟨(a,i+1,j), by simp only [pow_succ']; ring⟩
  have hv : ∀ x ∈ S, v*x ∈ S := by
    rintro _ ⟨⟨a,i,j⟩,rfl⟩
    exact ⟨(a,i,j+1), by simp only [pow_succ']; ring⟩
  have hX (i : Fin s) {x : A} (hx : x ∈ M) : f (X i)*x ∈ M := by
    obtain ⟨c,h|h⟩ := huv i
    · rw [h,add_mul,← Algebra.smul_def]
      exact add_mem (M.smul_mem c hx) (span_mul _ hu hx)
    · rw [h,add_mul,← Algebra.smul_def]
      exact add_mem (M.smul_mem c hx) (span_mul _ hv hx)
  refine ⟨E,top_unique ?_⟩
  intro x htop
  clear htop
  have hx : x ∈ Submodule.span (MvPolynomial (Fin s) ℂ) (↑E : Set A) := by
    rw [hE]
    exact Submodule.mem_top
  change x ∈ M
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨(⟨x,hx⟩,0,0),by simp⟩
  | zero => exact zero_mem _
  | add _ _ _ _ ih jh => exact add_mem ih jh
  | smul a x _ ih =>
    change f a * x ∈ M
    induction a using MvPolynomial.induction_on with
    | C c =>
      rw [show C c = algebraMap ℂ (MvPolynomial (Fin s) ℂ) c from rfl,
        f.commutes,← Algebra.smul_def]
      exact M.smul_mem _ ih
    | add a b ha hb => rw [map_add,add_mul]; exact add_mem ha hb
    | mul_X a i ha => rw [map_mul,mul_comm (f a),mul_assoc]; exact hX _ ha

private theorem center [Nontrivial A] [Algebra.FiniteType ℂ A] (ha : Two A)
    (I : Ideal A) (hr : ∀ x, ∃ c, x - algebraMap ℂ A c ∈ I) :
    ∃ u ∈ I, ∃ v ∈ I, ∃ E : Finset A, Submodule.span ℂ (Set.range fun t : E × ℕ × ℕ =>
      u^t.2.1*v^t.2.2*t.1.val) = ⊤ := by
  obtain ⟨s,f,hi,hf⟩ := exists_finite_inj_algHom_of_fg ℂ A
  have hs := ha _ _ hi
  let a (i : ℕ) := if h : i < s then f (X ⟨i,h⟩) else 0
  obtain ⟨c,hc⟩ := hr (a 0)
  obtain ⟨d,hd⟩ := hr (a 1)
  refine ⟨_,hc,_,hd,normalized f hf _ _ ?_⟩
  rintro ⟨i,hi⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact ⟨c,.inl (by rw [add_sub_cancel,show a 0 = _ from dite_eq_left hi])⟩
  · exact ⟨d,.inr (by rw [add_sub_cancel,show a 1 = _ from dite_eq_left hi])⟩

private theorem rectangle_span (I : Ideal A) {u v : A} (hu : u ∈ I) (hv : v ∈ I)
    {E : Finset A} (hE : Submodule.span ℂ (Set.range fun t : E × ℕ × ℕ =>
      u^t.2.1*v^t.2.2*t.1.val) = ⊤) (n : ℕ) :
    Submodule.span ℂ (Set.range fun t : E × Fin n × Fin n =>
      Ideal.Quotient.mkₐ ℂ (I^n) (u^t.2.1.val*v^t.2.2.val*t.1.val)) = ⊤ := by
  let q := Ideal.Quotient.mkₐ ℂ (I^n)
  apply top_unique
  intro y htop
  clear htop
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (I^n) y
  have hx : x ∈ Submodule.span ℂ (Set.range fun t : E × ℕ × ℕ =>
      u^t.2.1*v^t.2.2*t.1.val) := by rw [hE]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
  | mem x hx =>
    obtain ⟨⟨a,i,j⟩,rfl⟩ := hx
    have aux {w : A} {i : ℕ} (hw : w ∈ I) (hi : ¬i < n) : q (w^i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_pow_right (le_of_not_gt hi)
        (Ideal.pow_mem_pow hw _))
    change q (u^i*v^j*a.val) ∈ _
    by_cases hi : i < n
    · by_cases hj : j < n
      · exact Submodule.subset_span ⟨(a,⟨i,hi⟩,⟨j,hj⟩),rfl⟩
      rw [map_mul,map_mul,aux hv hj,mul_zero,zero_mul]
      exact zero_mem _
    rw [map_mul,map_mul,aux hu hi,zero_mul,zero_mul]
    exact zero_mem _

theorem Two.bound [Nontrivial A] [Algebra.FiniteType ℂ A] (ha : Two A)
    (I : Ideal A) (hr : ∀ x, ∃ c, x - algebraMap ℂ A c ∈ I) :
    ∃ C : ℕ, ∀ n : ℕ, FiniteDimensional ℂ (A ⧸ I^n) ∧ finrank ℂ (A ⧸ I^n) ≤ C*n^2 := by
  classical
  obtain ⟨u,hu,v,hv,E,hE⟩ := center ha I hr
  refine ⟨E.card,fun n => ?_⟩
  have hs := rectangle_span I hu hv hE n
  let b := fun t : E × Fin n × Fin n =>
    Ideal.Quotient.mkₐ ℂ (I^n) (u^t.2.1.val*v^t.2.2.val*t.1.val)
  refine ⟨Module.Finite.of_fg_top (hs ▸ Submodule.fg_span (Set.finite_range b)),?_⟩
  have ht : finrank ℂ (Submodule.span ℂ (Set.range b)) ≤ Fintype.card (E × Fin n × Fin n) :=
    finrank_range_le_card b
  rw [show Submodule.span ℂ (Set.range b) = ⊤ from hs] at ht
  simpa [pow_two] using ht

theorem Two.surface [Nontrivial A] [Algebra.FiniteType ℂ A] (ha : Two A)
    (p : Fixed A) : p.Surface := by
  obtain ⟨C,hC⟩ := ha.bound _ p.residue
  exact ⟨C,fun n => (hC n).2⟩

end

end QS.ParticularAlg.Fast.Branch
