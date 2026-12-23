module

public import QS.Lib.ClockCurveExclusionHarmonic
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The indicial determinant at an ordinary curvature pole. We only need the range
between orders one and two for the principal parts. -/

@[expose] public section

namespace QS.ClockCurve.Curve

noncomputable section

def det (g : ℂ) (s : ℚ) : ℂ :=
  12*g^2+(16*(s:ℂ)^2-40*s+30)*g+(s:ℂ)^2-s

def NoFraction (g : ℂ) := ∀ s : ℚ, 1 < s → s < 2 → det g s ≠ 0

private theorem no_root {a b d s : ℚ} {g : ℂ}
    (h : (a:ℂ)*g^2+b*g+d = 0) (hd : ¬ IsSquare (b^2-4*a*d))
    (hs : a*(s^2-s)-12*d ≠ 0) : det g s ≠ 0 := by
  intro he
  let A := a*(16*s^2-40*s+30)-12*b
  let C := a*(s^2-s)-12*d
  have hc : (C : ℂ) ≠ 0 := by exact_mod_cast (show C ≠ 0 from hs)
  have ha : (A:ℂ)*g + C = 0 := by
    unfold det at he
    unfold A C
    push_cast
    linear_combination (a:ℂ)*he - 12*h
  have hn : (A:ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_add] at ha
    exact hc ha
  have hg : g = ((-C/A : ℚ) : ℂ) := by
    push_cast
    apply (eq_div_iff hn).mpr
    linear_combination ha
  rw [hg] at h
  have hh : a*(-C/A)^2+b*(-C/A)+d = 0 := by exact_mod_cast h
  apply hd
  exact ⟨2*a*(-C/A)+b, by linear_combination -4*a*hh⟩

theorem fast_indicial {g : ℂ} (h : fastEq g = 0) : NoFraction g := by
  intro s h₁ _
  refine no_root (a := 1228) (b := -172) (d := -3) ?_ (by decide +kernel) ?_
  · unfold fastEq at h
    push_cast
    linear_combination h
  · exact ne_of_gt (by nlinarith)

theorem linear_indicial {g : ℂ} (h : linearEq g = 0) : NoFraction g := by
  intro s h₁ h₂
  refine no_root (a := 8497225) (b := 14984849) (d := 5666416) ?_ (by decide +kernel) ?_
  · unfold linearEq at h
    push_cast
    exact h
  · exact ne_of_lt (by nlinarith [mul_pos (sub_pos.mpr h₂) (by linarith : 0 < s+1)])

theorem free_indicial : NoFraction (-1) := by
  intro s h₁ h₂ he
  have h : -3*(5*(s:ℂ)-3)*(s-2) = 0 := by
    unfold det at he
    linear_combination he
  have h' : -3*(5*s-3)*(s-2) = 0 := by exact_mod_cast h
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)) h'

theorem half_indicial (s : ℚ) (h : det (-1/4) s = 0) : s = 3/2 := by
  have he : -3*((s:ℂ)-3/2)^2 = 0 := by
    unfold det at h
    linear_combination h
  have he' : -3*(s-3/2)^2 = 0 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he').resolve_left (by norm_num)))

end

end QS.ClockCurve.Curve
