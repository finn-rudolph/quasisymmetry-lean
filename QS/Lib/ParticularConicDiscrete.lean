module

public import QS.Lib.MomentFieldOrder
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Tactic.Linarith

/-! Restrict an ambient rational order to a subfield on which its values are discrete. -/

public section

namespace QS.ParticularConic

open scoped WithZero
open MomentField

variable {K E : Type*} [Field K] [Field E] {ord : K → ℚ}

/-- Match the order sign to the multiplicative conventions of `ParticularPlaces`. -/
theorem discreteValuation (i : E →+* K) (ho : IsOrder ord) {δ : ℚ} (hδ : 0 < δ)
    (hd : ∀ x : E, x ≠ 0 → ∃ k : ℤ, ord (i x) = k * δ) :
    ∃ v : Valuation E ℤᵐ⁰, ∀ x : E, x ≠ 0 →
      (v x < 1 ↔ 0 < ord (i x)) ∧ (1 < v x ↔ ord (i x) < 0) := by
  classical
  have aux : ∀ x : E, ∃ k : ℤ, x ≠ 0 → ord (i x) = k * δ := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, fun h => False.elim (h hx)⟩
    obtain ⟨k, hk⟩ := hd x hx
    exact ⟨k, fun _ => hk⟩
  choose j hj using aux
  have nz : ∀ x : E, x ≠ 0 → i x ≠ 0 := fun _ hx => (map_ne_zero i).mpr hx
  have j1 : j 1 = 0 := by
    have h := hj 1 one_ne_zero
    rw [map_one, ho.one] at h
    exact_mod_cast (mul_eq_zero.mp h.symm).resolve_right hδ.ne'
  have anti : ∀ x y : E, x ≠ 0 → y ≠ 0 → ord (i x) ≤ ord (i y) → -j y ≤ -j x := by
    intro x y hx hy h
    rw [hj _ hx, hj _ hy, mul_le_mul_iff_left₀ hδ] at h
    exact neg_le_neg (by exact_mod_cast h)
  let v : Valuation E ℤᵐ⁰ :=
    { toFun := fun x => if x = 0 then 0 else ((Multiplicative.ofAdd (-j x) : Multiplicative ℤ) : ℤᵐ⁰)
      map_zero' := ite_eq_left rfl
      map_one' := by rw [ite_eq_right one_ne_zero, j1, neg_zero, ofAdd_zero, WithZero.coe_one]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        have h := hj (x * y) (mul_ne_zero hx hy)
        rw [map_mul, ho.mul _ _ (nz _ hx) (nz _ hy), hj _ hx, hj _ hy, ← add_mul,
          mul_left_inj' hδ.ne'] at h
        have hxy : j (x * y) = j x + j y := by exact_mod_cast h.symm
        simp only [ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy,
          hxy, neg_add, ofAdd_add, WithZero.coe_mul]
      map_add_le_max' := by
        intro x y
        by_cases hxy : x + y = 0
        · simp [hxy]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [ite_eq_right hxy, ite_eq_right hx, ite_eq_right hy]
        have h := ho.add _ _ (nz _ hx) (nz _ hy) (by rw [← map_add]; exact nz _ hxy)
        rw [← map_add, min_le_iff] at h
        rcases h with h | h
        · exact le_max_of_le_left (WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr
            (anti _ _ hx hxy h)))
        · exact le_max_of_le_right (WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr
            (anti _ _ hy hxy h))) }
  refine ⟨v, fun x hx => ?_⟩
  have hv : v x = ((Multiplicative.ofAdd (-j x) : Multiplicative ℤ) : ℤᵐ⁰) := ite_eq_right hx
  have h1 : (1 : ℤᵐ⁰) = ((Multiplicative.ofAdd (0 : ℤ) : Multiplicative ℤ) : ℤᵐ⁰) := by
    rw [ofAdd_zero, WithZero.coe_one]
  rw [hv, h1, WithZero.coe_lt_coe, WithZero.coe_lt_coe,
    Multiplicative.ofAdd_lt, Multiplicative.ofAdd_lt, hj x hx,
    mul_pos_iff_of_pos_right hδ, show ((j x : ℚ) * δ < 0) ↔ (j x : ℚ) < 0 by
      conv_lhs => rhs; rw [← zero_mul δ]
      exact mul_lt_mul_iff_left₀ hδ]
  simp

end QS.ParticularConic
