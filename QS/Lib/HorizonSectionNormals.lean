module

public import QS.Lib.HorizonSectionOrders
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Change between the polynomial normals A,B,S,G and the four
deviations used by the projection. Only 2 and 5 are cancelled. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open Velocity Slice

noncomputable section

variable {T : Type*} [CommRing T]

private theorem normals_iff (v a b s : T)
    (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)) :
    ((1+4*1)*a+1 = 0 ∧ 1*b+v*(a+2*1) = 0 ∧
     1*(2*s)+v*(1+a+4*1*a-4*a^2-8*1^2) = 0 ∧ 1^2+v^2 = 0) ↔
    (1+v^2 = 0 ∧ 25*a+5 = 0 ∧ 25*b+45*v = 0 ∧ 625*s-2550*v = 0) := by
  constructor
  · rintro ⟨ha,hb,hs,hg⟩
    refine ⟨by simpa using hg,?_,?_,?_⟩
    · linear_combination 5*ha
    · linear_combination 25*hb - 5*v*ha
    apply (show IsUnit (2:T) from hu 2 (by decide)).mul_left_cancel
    linear_combination 625*hs + v*(500*a-725)*ha
  rintro ⟨hg,ha,hb,hs⟩
  refine ⟨?_,?_,?_,by simpa using hg⟩
  · apply (show IsUnit (5:T) from hu 5 (by decide)).mul_left_cancel
    linear_combination ha
  · apply (show IsUnit (25:T) from hu 25 (by decide)).mul_left_cancel
    linear_combination hb+v*ha
  apply (show IsUnit (625:T) from hu 625 (by decide)).mul_left_cancel
  linear_combination 2*hs - v*(100*a-145)*ha

variable {K : Type*} [Field K] [CharZero K] {D : Derivation ℤ K K} {x : ℕ → K}
  {V : ValuationSubring K} {R : Subring K} {δ : Derivation ℤ R R} {t : R}
  (p : Locus D x V) (h : Patch D x V R δ t)

/-- These entries belong to R by regularity of the compact chart. -/
def V₀ : R := ⟨_,(chart p h).V⟩
def Y₀ : R := ⟨y x/3648,by
  rw [div_eq_mul_inv]
  exact R.mul_mem (chart p h).Y₀.mem ((chart p h).inv_nat 3648)⟩
def eighth : R := ⟨(8:K)⁻¹,(chart p h).inv_nat 8⟩

def Four (x : ℕ → K) (I : Ideal R) : Prop :=
  ∀ z : R, z.val ∈ [A x,B x,S x,G x] → z ∈ I

omit [CharZero K] in
theorem upper (b : R) (hb : b.val ∈ [A x,B x,S x,G x]) :
    b ∈ normal R x :=
  Ideal.subset_span (by
    simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at hb ⊢
    tauto)

include p h

theorem ready : Ready (coords p h) (Y₀ p h) t := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩ <;> apply Subtype.ext
  · change 25*u x = 25*(t.val+1)
    rw [h.section_eq,sub_add_cancel]
  · change y x/24 = 152*(y x/3648)
    ring
  · simp [coords_val,input,RowLift.consts]
  · simp [coords_val,input,RowLift.consts]

theorem change_iff (I : Ideal R) (ht : t ∈ I) :
    Four x I ↔
      g (V₀ p h) ∈ I ∧ coords p h 40+5 ∈ I ∧ coords p h 41+45*V₀ p h ∈ I ∧
        coords p h 42-2550*V₀ p h ∈ I := by
  let H := chart p h
  let U : R := ⟨_,H.U⟩
  let a' : R := ⟨_,H.alpha⟩
  let b' : R := ⟨_,H.beta⟩
  let s' : R := ⟨_,H.jet⟩
  let V' := V₀ p h
  let a₁ := (1+4*U)*a'+U
  let b₁ := U*b'+V'*(a'+2*U)
  let s₁ := U*(2*s')+V'*(U+a'+4*U*a'-4*a'^2-8*U^2)
  let g₁ := U^2+V'^2
  have ha : a₁.val = A x := rfl
  have hb : b₁.val = B x := rfl
  have hs : s₁.val = S x := rfl
  have hg : g₁.val = G x := rfl
  have hf : Four x I ↔ a₁ ∈ I ∧ b₁ ∈ I ∧ s₁ ∈ I ∧ g₁ ∈ I := by
    constructor
    · intro he
      exact ⟨he _ (by simp [ha]),he _ (by simp [hb]),he _ (by simp [hs]),he _ (by simp [hg])⟩
    rintro ⟨h₁,h₂,h₃,h₄⟩ z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with hz|hz|hz|hz
    · exact (show z = a₁ from Subtype.ext (hz.trans ha.symm)).symm ▸ h₁
    · exact (show z = b₁ from Subtype.ext (hz.trans hb.symm)).symm ▸ h₂
    · exact (show z = s₁ from Subtype.ext (hz.trans hs.symm)).symm ▸ h₃
    exact (show z = g₁ from Subtype.ext (hz.trans hg.symm)).symm ▸ h₄
  have h40 : coords p h 40 = 25*a' := rfl
  have h41 : coords p h 41 = 25*b' := rfl
  have h42 : coords p h 42 = 625*s' := rfl
  have hu : Ideal.Quotient.mk I U = 1 := by
    rw [← map_one (Ideal.Quotient.mk I),Ideal.Quotient.eq,show U-1 = t from
      Subtype.ext h.section_eq.symm]
    exact ht
  have hn (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R ⧸ I) := by
    simpa only [map_natCast] using (h.number _ hn).map (Ideal.Quotient.mk I)
  rw [hf,h40,h41,h42]
  simp only [a₁,b₁,s₁,g₁,V',g,← Ideal.Quotient.eq_zero_iff_mem,map_add,map_sub,
    map_mul,map_pow,map_one,map_ofNat,hu]
  exact normals_iff _ _ _ _ hn

end
end QS.IndependentClock.Horizon.Fiber
