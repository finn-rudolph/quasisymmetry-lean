module

public import QS.Lib.MomentFieldCoefficientRational
public import QS.Lib.MomentFieldValuationPole
public import QS.Lib.MomentFieldValuationExtend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A place of the differential field where a given nonconstant function has a pole. The valuation
need not respect the derivation. We only specialize algebraic equations at it, taking all
derivatives beforehand. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField IsLocalRing

noncomputable section

variable {F : Type*} [Field F]

section

variable [Algebra ℝ F] {D : F → F}

def constants (h : IsRealDeriv D) : IntermediateField ℝ F where
  carrier := {x | D x = 0}
  algebraMap_mem' := h.const
  mul_mem' := fun {x y} hx hy => show D (x * y) = 0 by
    rw [h.mul, show D x = 0 from hx, show D y = 0 from hy, zero_mul, mul_zero, add_zero]
  add_mem' := fun {x y} hx hy => show D (x + y) = 0 by
    rw [h.add, show D x = 0 from hx, show D y = 0 from hy, add_zero]
  inv_mem' := fun {x} hx => show D x⁻¹ = 0 by
    by_cases h0 : x = 0
    · rw [h0, inv_zero, h.zero]
    · rw [h.inv h0, show D x = 0 from hx, neg_zero, zero_mul]

theorem pole [CharZero F] (h : IsRealDeriv D) {T : F} (hT : D T ≠ 0) :
    ∃ (W : ValuationSubring F) (E : W), (E : F) = T⁻¹ ∧ E ≠ 0 ∧ residue W E = 0 ∧
      ∀ x : F, D x = 0 → x ∈ W := by
  have t0 : T ≠ 0 := fun e => hT (by rw [e, h.zero])
  have ht : Transcendental (constants h) T :=
    h.transcendental_of_deriv_ne_zero (fun _ ha => ha) hT
  obtain ⟨ord,ho,hc,he⟩ := exists_isOrder_pole ht
  have hv : 0 < ord T⁻¹ := by rw [ho.inv t0, he, neg_neg]; exact zero_lt_one
  have hm : T⁻¹ ∈ ho.valuationSubring := ho.mem_valuationSubring.mpr (Or.inr hv.le)
  refine ⟨ho.valuationSubring, ⟨T⁻¹,hm⟩, rfl, fun e => inv_ne_zero t0
    (congrArg Subtype.val e), ?_, ?_⟩
  · exact not_ne_iff.mp (fun hn => ho.not_isUnit_of_pos hm (inv_ne_zero t0) hv
      ((residue_ne_zero_iff_isUnit _).mp hn))
  · intro x hx
    apply ho.mem_valuationSubring.mpr
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr (hc (⟨x,hx⟩ : constants h)
        (fun e => hx0 (congrArg Subtype.val e))).ge

theorem residueCharZero (h : IsRealDeriv D) {W : ValuationSubring F}
    (b : ∀ x : F, D x = 0 → x ∈ W) : CharZero (ResidueField W) := by
  let f : ℝ →+* W :=
    (algebraMap ℝ F).codRestrict W.toSubring (fun x => b _ (h.const x))
  let g := (residue W).comp f
  exact ⟨fun a c he => Nat.cast_injective (R := ℝ) (g.injective
    (by rw [map_natCast, map_natCast]; exact he))⟩

end

/-- Normalize a projective pair over the valuation ring. -/
theorem project (W : ValuationSubring F) (A B : F) :
    ∃ s x y : W, (s : F) ≠ 0 ∧ (x : F) = s * A ∧ (y : F) = s * B ∧
      (s = 1 ∨ x = 1 ∨ y = 1) := by
  by_cases ha : A ∈ W
  · by_cases hb : B ∈ W
    · exact ⟨1,⟨A,ha⟩,⟨B,hb⟩,one_ne_zero,(one_mul A).symm,(one_mul B).symm,Or.inl rfl⟩
    have hb0 : B ≠ 0 := fun e => hb (e.symm ▸ W.zero_mem)
    have hbi := (W.mem_or_inv_mem B).resolve_left hb
    exact ⟨⟨B⁻¹,hbi⟩,⟨B⁻¹*A,W.mul_mem _ _ hbi ha⟩,1,inv_ne_zero hb0,rfl,
      (inv_mul_cancel₀ hb0).symm,Or.inr (Or.inr rfl)⟩
  have ha0 : A ≠ 0 := fun e => ha (e.symm ▸ W.zero_mem)
  have hai := (W.mem_or_inv_mem A).resolve_left ha
  rcases W.mem_or_inv_mem (A⁻¹*B) with hab | hba
  · exact ⟨⟨A⁻¹,hai⟩,1,⟨A⁻¹*B,hab⟩,inv_ne_zero ha0,
      (inv_mul_cancel₀ ha0).symm,rfl,Or.inr (Or.inl rfl)⟩
  · by_cases hb0 : B = 0
    · subst B
      exact ⟨⟨A⁻¹,hai⟩,1,0,inv_ne_zero ha0,
        (inv_mul_cancel₀ ha0).symm,(mul_zero _).symm,Or.inr (Or.inl rfl)⟩
    rw [mul_inv_rev, inv_inv] at hba
    have hbi : B⁻¹ ∈ W := by
      have hm := W.mul_mem _ _ hba hai
      rwa [mul_assoc, mul_inv_cancel₀ ha0, mul_one] at hm
    exact ⟨⟨B⁻¹,hbi⟩,⟨B⁻¹*A,hba⟩,1,inv_ne_zero hb0,rfl,
      (inv_mul_cancel₀ hb0).symm,Or.inr (Or.inr rfl)⟩

theorem from_project {W : ValuationSubring F} {A : F} {s x : W}
    (hs : IsUnit s) (hx : (x : F) = s * A) : A ∈ W := by
  obtain ⟨y,hy⟩ := hs.exists_left_inv
  have he : (y : F) * (s : F) = 1 := congrArg Subtype.val hy
  have e : (y : F) * (x : F) = A := by rw [hx, ← mul_assoc, he, one_mul]
  exact e ▸ W.mul_mem _ _ y.2 x.2

end

end QS.RankTransverse.V
