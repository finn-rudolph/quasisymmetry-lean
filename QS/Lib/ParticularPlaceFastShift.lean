module

public import QS.Lib.ParticularPlaceSpeedAbove
public import QS.Lib.ParticularPlaceTypes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Shared coefficients from the first three orders at a fast pole.
The tilt limit A is strictly imaginary and the profiles are real. -/

@[expose] public section

namespace QS.PressurePlace.Fast

open Pole

noncomputable section

def spinConst (p : PressureProfiles) :=
  (3 * (p.b 2 0 : ℂ) + 4 * p.b 1 2 - 17 * Hcoef p / 5 -
    19 * (dCoef p) ^ 2 / 90 + 649 * dCoef p / 180 + 37 / 180) / p.n

theorem no_real {a : ℂ} {x y z : ℝ} (ha : 2 * a ^ 2 = -1)
    (he : (x : ℂ) = (y : ℂ) + a * z) : x = y ∧ z = 0 := by
  have hs : 2 * (x - y) ^ 2 + z ^ 2 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [he, add_sub_cancel_left, mul_pow, ← mul_assoc, ha]
    ring
  have hz : z = 0 := by nlinarith [sq_nonneg (x - y)]
  rw [hz, Complex.ofReal_zero, mul_zero, add_zero] at he
  exact ⟨Complex.ofReal_injective he, hz⟩

theorem profile {p : PressureProfiles} {a : ℂ}
    (ha : 2 * a ^ 2 = -1)
    (he : (delta p : ℂ) = (dCoef p - 7) / 12 + a * p.b 1 1)
    (hc : Ccoef p = -Hcoef p / 5 - (dCoef p) ^ 2 / 120 - dCoef p / 10 + 13 / 40 +
      a * (7 * ((p.b 0 3 : ℂ) - p.b 2 1) / 5)) :
    FastProfile (delta p) (dCoef p) (Hcoef p) (Ccoef p) := by
  let d := 2 - 4 * p.b 2 0 + 2 * p.b 0 2 - p.pp
  let H := p.j₂ / p.n
  have hd : dCoef p = d := by unfold d dCoef; push_cast; rfl
  have hH : Hcoef p = H := by unfold H Hcoef; push_cast; rfl
  rw [hd] at he
  rw [hd, hH] at hc
  have hh := no_real (x := delta p) (y := (d - 7) / 12) (z := p.b 1 1) ha (by
    push_cast; exact he)
  have h1 := no_real (x := p.b 3 0 - p.b 1 2)
    (y := -H / 5 - d ^ 2 / 120 - d / 10 + 13 / 40)
    (z := 7 * (p.b 0 3 - p.b 2 1) / 5) ha (by push_cast; exact hc)
  unfold FastProfile Ccoef
  rw [hd, hH, hh.1, ← Complex.ofReal_sub, h1.1]
  push_cast
  exact ⟨by ring, rfl⟩

end

end QS.PressurePlace.Fast
