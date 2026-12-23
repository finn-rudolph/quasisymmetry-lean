module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Eliminate the first nonintegral corrections to speed and spin.
The determinant has no rational root at a clock index strictly above
−2. A new first cosine can only enter at clock index −1/3. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.SlowCase.Linear

structure System (l : ℚ) (a b x : ℂ) : Prop where
  q : 9*a*l+27*a+12*b*(l:ℂ)^2+46*b*l+30*b+4*x = 0
  col : 27*a*l+171*a+51*b*(l:ℂ)^2+265*b*l+176*b+25*x = 0

namespace System

variable {l : ℚ} {a b x : ℂ}

theorem nonsquare (l : ℚ) : 15*l^2+7*l-14 ≠ 0 := by
  intro h
  have hir : Irrational (Real.sqrt 889) := by norm_num
  have h₁ : (30*(l:ℝ)+7)^2 = 889 := by
    have hh : 15*(l:ℝ)^2+7*l-14 = 0 := by exact_mod_cast h
    linear_combination 60*hh
  apply hir
  refine ⟨|30*l+7|,?_⟩
  push_cast
  rw [← h₁,Real.sqrt_sq_eq_abs]

theorem det (hl : -2 < l) : 9*((l:ℂ)+3)*(15*(l:ℂ)^2+7*l-14) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast (show l+3 ≠ 0 by linarith)))
    (by exact_mod_cast nonsquare l)

theorem trivial (h : System l a b x) (hl : -2 < l) (hx : x = 0) : a = 0 ∧ b = 0 := by
  subst x
  have hv := det hl
  constructor
  · apply mul_left_cancel₀ hv
    linear_combination (51*(l:ℂ)^2+265*l+176)*h.q - (12*(l:ℂ)^2+46*l+30)*h.col
  · apply mul_left_cancel₀ hv
    linear_combination (9*(l:ℂ)+27)*h.col - (27*(l:ℂ)+171)*h.q

theorem special (h : System l a b x) (hl : l = -1/3) : 66*a = -5*x ∧ 22*b = -3*x := by
  have hq := h.q
  have hc := h.col
  subst l
  push_cast at hq hc
  constructor
  · linear_combination -35*hq/2+3*hc
  · linear_combination 81*hq/8-3*hc/2

end System

end QS.ClockCurve.Curve.Rates.SlowCase.Linear
