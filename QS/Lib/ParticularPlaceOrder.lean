module

public import QS.Lib.MomentFieldOrder
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Passing between a discrete valuation and the rational orders used in
`MomentField`. A choice of generator is only needed in the reverse direction. -/

@[expose] public section

namespace QS.PressurePlace

open MomentField
open scoped WithZero

variable {K : Type*} [Field K]

noncomputable def ord (v : Valuation K ℤᵐ⁰) (x : K) : ℚ := -((WithZero.log (v x) : ℤ) : ℚ)

theorem ord_isOrder (v : Valuation K ℤᵐ⁰) : IsOrder (ord v) where
  mul x y hx hy := by
    simp only [ord, map_mul, WithZero.log_mul (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy),
      Int.cast_add]
    ring
  add x y hx hy hxy := by
    rcases v.map_add' x y with h | h
    · refine min_le_of_left_le (neg_le_neg ?_)
      exact_mod_cast (WithZero.log_le_log (v.ne_zero_iff.mpr hxy) (v.ne_zero_iff.mpr hx)).mpr h
    · refine min_le_of_right_le (neg_le_neg ?_)
      exact_mod_cast (WithZero.log_le_log (v.ne_zero_iff.mpr hxy) (v.ne_zero_iff.mpr hy)).mpr h

variable {v : Valuation K ℤᵐ⁰} {x y : K}

theorem ord_le (hx : x ≠ 0) (hy : y ≠ 0) : ord v x ≤ ord v y ↔ v y ≤ v x := by
  simp only [ord, neg_le_neg_iff, Int.cast_le,
    WithZero.log_le_log (v.ne_zero_iff.mpr hy) (v.ne_zero_iff.mpr hx)]

theorem ord_lt (hx : x ≠ 0) (hy : y ≠ 0) : ord v x < ord v y ↔ v y < v x := by
  simp only [ord, neg_lt_neg_iff, Int.cast_lt,
    WithZero.log_lt_log (v.ne_zero_iff.mpr hy) (v.ne_zero_iff.mpr hx)]

theorem ordGe_iff (hy : y ≠ 0) : OrdGe (ord v) x (ord v y) ↔ v x ≤ v y := by
  by_cases hx : x = 0
  · simp [OrdGe, hx]
  simp only [OrdGe, hx, false_or, ord_le hy hx]

theorem ordGe_zero : OrdGe (ord v) x 0 ↔ v x ≤ 1 := by
  simpa only [(ord_isOrder v).one, map_one] using ordGe_iff (v := v) (x := x) (y := 1) one_ne_zero

theorem ord_pos (hx : x ≠ 0) : 0 < ord v x ↔ v x < 1 := by
  simpa only [(ord_isOrder v).one, map_one] using ord_lt (v := v) one_ne_zero hx

theorem ord_neg (hx : x ≠ 0) : ord v x < 0 ↔ 1 < v x := by
  simpa only [(ord_isOrder v).one, map_one] using ord_lt (v := v) hx one_ne_zero

theorem ord_zero (h : v x = 1) : ord v x = 0 := by simp [ord, h]

/-- Rescale a discrete rational order to the integer value group. We only
require the orders to be multiples of σ. -/
theorem valuation_of_discrete {o : K → ℚ} (ho : IsOrder o) {σ : ℚ} (hσ : 0 < σ)
    (hd : ∀ x : K, x ≠ 0 → ∃ j : ℤ, o x = j * σ) :
    ∃ v : Valuation K ℤᵐ⁰, ∀ x ≠ 0, o x = ord v x * σ := by
  classical
  let m (x : K) : ℤ := if h : x = 0 then 0 else Classical.choose (hd x h)
  have hm (x : K) (h : x ≠ 0) : o x = (m x : ℚ) * σ := by
    simp only [m, dite_eq_right h]
    exact Classical.choose_spec (hd x h)
  let w (x : K) : ℤᵐ⁰ := if x = 0 then 0 else WithZero.exp (-m x)
  have w0 : w 0 = 0 := by simp [w]
  have hw (x : K) (h : x ≠ 0) : w x = WithZero.exp (-m x) := ite_eq_right h
  have hwle (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (hle : o y ≤ o x) : w x ≤ w y := by
    rw [hw x hx, hw y hy, WithZero.exp_le_exp, neg_le_neg_iff]
    rw [hm x hx, hm y hy] at hle
    exact_mod_cast (le_of_mul_le_mul_right hle hσ)
  have w1 : w 1 = 1 := by
    have h : m 1 = 0 := by
      have e := hm 1 one_ne_zero
      rw [ho.one] at e
      exact_mod_cast (mul_eq_zero.mp e.symm).resolve_right hσ.ne'
    rw [hw 1 one_ne_zero, h, neg_zero, WithZero.exp_zero]
  have wmul (x y : K) : w (x * y) = w x * w y := by
    by_cases hx : x = 0
    · simp [hx, w0]
    by_cases hy : y = 0
    · simp [hy, w0]
    have hxy := mul_ne_zero hx hy
    have e : m (x * y) = m x + m y := by
      have h := ho.mul x y hx hy
      rw [hm _ hxy, hm _ hx, hm _ hy, ← add_mul] at h
      exact_mod_cast mul_right_cancel₀ hσ.ne' h
    rw [hw _ hxy, hw _ hx, hw _ hy, e, neg_add, WithZero.exp_add]
  have wadd (x y : K) : w (x + y) ≤ max (w x) (w y) := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hxy : x + y = 0
    · simp [hxy, w0]
    rcases min_le_iff.mp (ho.add x y hx hy hxy) with h | h
    · exact le_max_of_le_left (hwle _ _ hxy hx h)
    · exact le_max_of_le_right (hwle _ _ hxy hy h)
  let u : Valuation K ℤᵐ⁰ := {
    toFun := w
    map_zero' := w0
    map_one' := w1
    map_mul' := wmul
    map_add_le_max' := wadd }
  refine ⟨u, fun x hx => ?_⟩
  change o x = -((WithZero.log (w x) : ℤ) : ℚ) * σ
  rw [hw x hx, WithZero.log_exp, Int.cast_neg, neg_neg, ← hm _ hx]

end QS.PressurePlace
