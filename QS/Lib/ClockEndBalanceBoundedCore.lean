module

public import QS.Lib.ClockEndBalanceFullEnd
public import QS.Lib.ClockEndBalanceMatch
public import QS.Lib.ClockEndBalanceIntegerInput
import Mathlib.Tactic.NormNum

/-!
# The bounded-spin branch

Riccati is resonant at unit clock speed. After proving that the scaled
tilt correction is regular, take its derivative at the place. This gives
a zero spin residue directly.
-/

public section

namespace QS.ClockCurve.Curve

open ActiveClock LaurentSeries Envelope Rates Rates.Stationary

variable {u : Curve} {w : EndPlace u} {t : ℂ}

theorem Signed.full_zero (h : Signed w 1) (hr : w.index u.k = 1) (ht : AtValue w u.Y t) :
    t = 0 := by
  have hc := w.correction_bound h.hk h.growing (y := 1) one_ne_zero
    (one_mem u.E) w.law.one.le (by rw [div_one]; exact ht.regular)
    (by rw [hr,show w.index 1 = 0 by rw [EndPlace.index,w.law.one,zero_div]]; norm_num)
  obtain ⟨z,hz⟩ := w.regular_value (EndPlace.correction_mem (one_mem u.E)) hc
  have hh := w.drift_val h.growing (y := 1) one_ne_zero (one_mem u.E)
  rw [hr,show w.index 1 = 0 by rw [EndPlace.index,w.law.one,zero_div],
    show (2*1-0-2:ℚ) = 0 by norm_num,EndPlace.rate,Rat.cast_zero,mul_zero] at hh
  have h₁ := (hz.D (EndPlace.correction_mem (one_mem u.E))).sub (hh.mul hz)
  rw [correction_D u one_ne_zero,inv_one,mul_one,div_one,zero_mul,sub_zero] at h₁
  have hK : AtValue w u.K⁻¹ 0 := by rw [AtValue,map_zero,sub_zero]; exact w.inv_K h.hk
  have h₂ := ((AtValue.fixed w (2*u.n)).mul ht).sub (((AtValue.fixed w u.n).pow 2).mul hK)
  rw [map_mul,map_ofNat,mul_zero,sub_zero] at h₂
  exact (mul_eq_zero.mp (h₂.unique h₁)).resolve_left (mul_ne_zero two_ne_zero u.nn)

namespace Rates.Stationary

variable {a b l m : ℂ} (f : Stationary w 1 t a b l m)
include f

theorem spin_value : AtValue w u.Y t := by
  have ht := f.fit.spin 0
  change AtValue w (u.Y/1) t at ht
  rwa [div_one] at ht

theorem half_profile (hr : w.index u.k = 1/2) (ha : a = 0) : u.Signature 0 (1/12) := by
  have hh := f.signature rfl ha
  norm_num [hr] at hh ⊢
  exact hh

theorem full_profile (hr : w.index u.k = 1) (ha : a = 0) : u.Signature (-1/2) (1/6) := by
  have hh := f.signature rfl ha
  norm_num [hr] at hh ⊢
  exact hh

theorem three_quarters_profile (hr : w.index u.k = 3/4) (ha : a = 0) :
    u.Signature (-1/4) (1/16) := by
  have hh := f.signature rfl ha
  norm_num [hr] at hh ⊢
  exact hh

end Rates.Stationary

end QS.ClockCurve.Curve
