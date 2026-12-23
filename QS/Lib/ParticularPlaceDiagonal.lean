module

public import QS.Lib.ParticularPlaceScaledMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A face of Q₂ in which the three components have the same
nominal size. Actual amplitudes can vanish. -/

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t : F} {r : PressureProfiles} {a X P T H R : ℂ}

open Rows

theorem Rows.QIdentity.diagonal (hq : QIdentity h r x p Y)
    (l : Scale h v t) (ht : HasLimit v (t * (h.diff t / t)) a)
    (hx : HasLimit v (t * x) X) (hp : HasLimit v (t * p) P) (hy : HasLimit v (t * Y) T)
    (hh : HasLimit v (t * k⁻¹ ^ 2) H) (hk : HasLimit v (k ^ 2 * t ^ 2) R) :
    (24 * a ^ 2 + (16 * P + 4 * X) * a - 4 * X * P + 8 * (r.n : ℂ) ^ 2 * H ^ 2 -
      12 * r.n * H * T) * (P ^ 2 + T ^ 2) +
    R * (dCoef r * X ^ 2 - 6 * X * P - 2 * a * P) = 0 := by
  have hv := l.place
  have hw := l.zero.pow hv 2
  norm_num at hw
  have hb := Scale.log_mul l.ne l.ne ht ht
  rw [← sq] at hb
  have he := hh.mul hy hv
  rw [show t * k⁻¹ ^ 2 * (t * Y) = t ^ 2 * k⁻¹ ^ 2 * Y by ring] at he
  have ha := hw.mul hy hv
  rw [show t ^ 2 * (t * Y) = t * t ^ 2 * Y by ring] at ha
  have hc := (hp.pow hv 2).add (hy.pow hv 2)
  rw [mul_pow, mul_pow, ← mul_add] at hc
  have hu := (hy.mul (l.deriv l.ne ht hp) hv).sub (hp.mul (l.deriv l.ne ht hy) hv)
  rw [show t * Y * (t * t * h.diff p) - t * p * (t * t * h.diff Y) =
      t * t ^ 2 * (Y * h.diff p - p * h.diff Y) by ring] at hu
  have h0 := hq.balance l (pow_ne_zero 2 l.ne) ht hb hw hx hp hh he ha hk hc hu
  unfold weighted at h0
  linear_combination h0

end QS.PressurePlace
