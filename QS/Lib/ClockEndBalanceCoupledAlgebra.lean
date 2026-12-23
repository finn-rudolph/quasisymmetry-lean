module

public import QS.Lib.ClockEndBalanceCoupledEnd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Scalar specialization of N minus the multiple of M. The sign
in the unmatched formula is the orientation of the tilt. -/

public section

namespace QS.ClockCurve.Curve.Rates.Coupled

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b l m : ℂ}

theorem half : final (1/2) 1 t (2*t^2+1/2) 0 = 18 := by
  unfold final value core
  ring

theorem two (he : 3*b = t*(t^2+1)) :
    final (2/3) 1 t 0 b = -32*(t^2+1)*(6*t^2+1)/9 := by
  unfold final value core
  linear_combination 32*t*he

theorem unmatched {r : ℚ} (hs : s = 1 ∨ s = -1)
    (hc : 9*(r:ℂ)*s+2*t^2-4 = 0) :
    final r s t 0 0 = -32*s*(t^2+1)*(32*t^2-1)*(2*t^2+5)^2/243 := by
  rcases hs with e|e
  · subst s
    rw [Rat.cast_one] at hc ⊢
    rw [show (r:ℂ) = (4-2*t^2)/9 by linear_combination hc/9]
    unfold final value core
    ring
  · subst s
    rw [Rat.cast_neg,Rat.cast_one] at hc ⊢
    rw [show (r:ℂ) = -(4-2*t^2)/9 by linear_combination -hc/9]
    unfold final value core
    ring

theorem inner {r : ℚ} :
    final r 1 0 a 0 = -96*(2*(r:ℂ)-1)*(r-1)^2+36*a := by
  unfold final value core
  ring

namespace Result

variable (h : Result w s t a b l m)
include h

theorem no_match (h₁ : 4*w.index u.k ≠ 1) (h₃ : 4*w.index u.k ≠ 3) :
    final (w.index u.k) s t a b = 0 := by
  have he := h.eq
  have hl : l = 0 := by by_contra hn; exact h₁ (h.ml hn)
  have hm : m = 0 := by by_contra hn; exact h₃ (h.mm hn)
  simpa [hl,hm] using he

end Result

end QS.ClockCurve.Curve.Rates.Coupled
