module

public import QS.Lib.ClockCurveExclusionShiftBound
public import QS.Lib.ClockCurveExclusionShiftChecks
public import QS.Lib.ClockCurveExclusionShiftEquation
public import QS.Lib.ClockCurveExclusionScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The two strict estimates at the intermediate weight. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open Pressure ActiveClock MomentField LaurentSeries Tilt

variable {u : Curve} (w : EndPlace u) {j : ℂ} {t : ℚ}

theorem j_nonzero (hj : j^2 = -1) : j ≠ 0 := by intro h; simp [h] at hj

theorem shift_bounds (hj : j^2 = -1) (ht : t < 0) (hq : -2*w.o u.k < t)
    (hx : OrdGe w.o (u.shift j) t) (ha : OrdGe w.o (u.cosMode 1 1) (3*t)) :
    Higher w.o (u.cosMode 1 1 - 2*u.shift j^3) (3*t) ∧
    Higher w.o (remainder u j) (4*t) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have h := w.shift_ge hx ha
  have hQ := verified w.law (fun a => w.toPlace.mem.mp (intCast_mem w.reg a)) ht hq
    h (rules_ok u hj) (Q_val u j) newQ_ok
  have hR := verified w.law (fun a => w.toPlace.mem.mp (intCast_mem w.reg a)) ht hq
    h (rules_ok u hj) (R_val u j) newR_ok
  norm_num only [Int.cast_ofNat, Int.cast_zero, zero_div, sub_zero, zero_mul,
    show (4:ℚ)-2/2 = 3 by norm_num] at hQ hR
  have h₀ : Higher w.o (u.K * (-64*(2*(c j*(c u.n/u.K*
      (u.cosMode 1 1 - 2*u.shift j^3)))))) (3*t) :=
    w.apply_scale 2 (by rw [Nat.cast_ofNat]; exact hQ)
  have he (x : Ser) : u.K * (-64*(2*(c j*(c u.n/u.K*x)))) =
      c (-128*j*u.n) * x := by
    rw [map_mul,map_mul,map_neg,map_ofNat]
    field_simp [u.nK]
    ring
  rw [he] at h₀
  have hn := mul_ne_zero (mul_ne_zero (by norm_num : (-128:ℂ) ≠ 0) (j_nonzero hj)) u.nn
  exact ⟨Higher.cancel w.law ((map_ne_zero c).mpr hn) (w.trivial _ hn) h₀,
    Higher.cancel w.law (by norm_num : (64:Ser) ≠ 0)
      (by simpa only [map_ofNat] using w.trivial 64 (by norm_num)) hR⟩

end QS.ClockCurve.Curve.EndPlace
