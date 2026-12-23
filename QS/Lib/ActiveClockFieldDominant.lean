module

public import QS.Lib.ActiveClockFieldForms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Simultaneous comparison of the leading terms at a pole of the clock. -/

public section

namespace QS.ActiveClock

open MomentField

variable {K : Type*} [Field K] [CharZero K] {k ν x a : K} {v : ℕ → K}

omit [CharZero K] in
theorem Form.column_val (v : ℕ → K) : column.val v = -12 * v 22 := by
  simp [column, val]

theorem Form.second_val (_hk : k ≠ 0) (hn : ν ≠ 0)
    (h₁ : v 1 = k⁻¹) (h₂ : v 2 = ν) (h₄ : v 4 = x) (h₅ : v 5 = x)
    (h₁₂ : v 12 = -(k ^ 2 * x ^ 2) / (2 * ν)) (h₁₉ : v 19 = a) :
    second.val v = (k ^ 4 / ν ^ 2 / 2) * x ^ 6 + 2 * x * a := by
  simp only [second, val, sum, prod, sq, cube, h₁, h₂, h₄, h₅, h₁₂, h₁₉]
  push_cast
  field_simp
  ring

theorem Form.third_val (hk : k ≠ 0) (hn : ν ≠ 0)
    (h₀ : v 0 = k) (h₁ : v 1 = k⁻¹) (h₂ : v 2 = ν) (h₃ : v 3 = ν⁻¹)
    (h₄ : v 4 = x) (h₅ : v 5 = x)
    (h₁₂ : v 12 = -(k ^ 2 * x ^ 2) / (2 * ν)) (h₁₉ : v 19 = a) (h₂₁ : v 21 = 0) :
    third.val v = 3 / (2 * k ^ 2) * (k ^ 4 / ν ^ 2 * x ^ 5 + 2 * a) ^ 2 := by
  simp only [third, val, sum, prod, sq, cube, h₀, h₁, h₂, h₃, h₄, h₅, h₁₂, h₁₉, h₂₁]
  push_cast
  field_simp
  ring

omit [CharZero K] in
theorem dominant_strict {o : K → ℚ} (ho : IsOrder o) {t : ℚ} {B : K}
    (h₂ : (2 : K) ≠ 0) (ho₂ : o 2 = 0)
    (hb : B ≠ 0) (hob : o B = 0) (hx : OrdGe o x t)
    (hq : Higher o (B / 2 * x ^ 6 + 2 * x * a) (6 * t))
    (hr : Higher o ((B * x ^ 5 + 2 * a) ^ 2) (10 * t)) :
    Higher o x t ∧ Higher o a (5 * t) := by
  have hs : Higher o (B * x ^ 5 + 2 * a) (5 * t) := by
    apply Higher.root ho (by decide : 0 < 2)
    convert hr using 1
    norm_num
    ring
  have h : Higher o ((B / 2) * x ^ 6) (6 * t) := by
    rw [show B / 2 * x ^ 6 = (B * x ^ 5 + 2 * a) * x -
      (B / 2 * x ^ 6 + 2 * x * a) by field_simp; ring]
    apply Higher.sub _ ho hq
    rw [show (6 : ℚ) * t = 5 * t + t by ring]
    exact hs.mul_ge ho hx
  have hx' : Higher o x t := by
    apply Higher.root ho (by decide : 0 < 6)
    have hh := Higher.cancel ho (div_ne_zero hb h₂)
      (by rw [ho.div hb h₂, hob, ho₂, sub_zero]) h
    simpa using hh
  have hx5 := (hx'.pow ho (by decide : 0 < 5)).mul_ge ho (OrdGe.of_eq hob)
  have h5 : Higher o (B * x ^ 5) (5 * t) := by simpa [mul_comm B] using hx5
  exact ⟨hx', Higher.cancel ho h₂ ho₂ (by simpa only [add_sub_cancel_left] using hs.sub ho h5)⟩

end QS.ActiveClock
