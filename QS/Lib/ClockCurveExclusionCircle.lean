module

public import QS.Lib.ClockCurveExclusionParam
public import QS.Lib.ClockCurveExclusionGuards
public import QS.Lib.ClockCurveExclusionWaveRates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Uniformize the quadratic chart by w=2t−1+2iZ. Nonzero
4m+1 keeps the conjugate half in the formulas. -/

@[expose] public section

namespace QS.ClockCurve.Rational

open Curve ActiveClock TaylorField LaurentSeries

noncomputable section

def w (t Z : Ser) := 2*t-1+2*c Complex.I*Z

def phaseT (m : ℂ) := (2+X₀+C₀ (4*m+1)/X₀)/4

def orbitData (a v m b d : ℂ) : Data :=
  let t := phaseT m
  let Z := -C₀ Complex.I*(X₀-C₀ (4*m+1)/X₀)/4
  { K := (t*(t-C₀ v)-C₀ v*C₀ m)/C₀ a
    A := (t-C₀ v)*Z/C₀ a
    b := C₀ b*(t-1/2)
    d := C₀ d*((t-1/2)^2-(C₀ m+1/4)/2) }

variable {u : Curve} {t Z : Ser} {r a v m : ℂ} (h : u.Orbit r a v m t Z)

include h

theorem factor : w t Z*(2*t-1-2*c Complex.I*Z) = c (4*m+1) := by
  rw [w,map_add,map_mul,map_ofNat,map_one]
  linear_combination 4*h.circle-4*Z^2*ci_sq

theorem eigen (hm : 4*m+1 ≠ 0) : Eigen (-Complex.I*u.n*r) (w t Z) := by
  have hn := (map_ne_zero c).mpr hm
  rw [← factor h] at hn
  apply eigen_of_ne _ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) u.nn) h.nr)
    (mul_ne_zero_iff.mp hn).1
  rw [w,map_add,map_sub,derivative_one,derivative_mul,diff_two,derivative_mul,
    derivative_mul,diff_two,derivative_C,h.speed]
  simp only [map_mul,map_neg]
  have hd := h.rate
  rw [map_mul] at hd
  linear_combination c Complex.I*hd + 2*c u.n*c r*Z*ci_sq

theorem orbit_model {b d : ℂ} (hm : 4*m+1 ≠ 0)
    (hb : u.sinMode 1 1 = c b*(t-1/2))
    (hd : u.sinMode 2 2 = c d*((t-1/2)^2-(c m+1/4)/2)) :
    Models u (eigen h hm) (orbitData a v m b d) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hn := (map_ne_zero c).mpr hm
  rw [← factor h] at hn
  have ha := (map_ne_zero c).mpr h.na
  let e := eigen h hm
  have hi : atPhase e (C₀ (4*m+1)/X₀) = 2*t-1-2*c Complex.I*Z := by
    rw [map_div₀,at_C,at_X,← factor h,mul_div_cancel_left₀ _ (mul_ne_zero_iff.mp hn).1]
  have ht : atPhase e (phaseT m) = t := by
    rw [phaseT,map_div₀,map_add,hi,map_add,map_ofNat,map_ofNat,at_X,w]
    ring
  have hz : atPhase e (-C₀ Complex.I*(X₀-C₀ (4*m+1)/X₀)/4) = Z := by
    rw [map_div₀,map_mul,map_neg,at_C,map_sub,hi,at_X,map_ofNat,w]
    linear_combination -Z*ci_sq
  change Models u e _
  constructor
  · simp only [orbitData,map_div₀,map_mul,map_sub,ht,at_C]
    exact (div_eq_iff ha).mpr (by rw [← h.shape,mul_comm])
  · rw [show (orbitData a v m b d).A =
        (phaseT m-C₀ v)*(-C₀ Complex.I*(X₀-C₀ (4*m+1)/X₀)/4)/C₀ a from rfl,
      map_div₀,map_mul,hz,map_sub,ht,at_C,at_C]
    exact (div_eq_iff ha).mpr (by rw [← h.angle,mul_comm])
  · simp only [orbitData,map_mul,map_sub,map_div₀,map_one,map_ofNat,ht,at_C,hb]
  · simp only [orbitData,map_mul,map_sub,map_add,map_pow,map_div₀,map_one,map_ofNat,ht,at_C,hd]

theorem orbit_rows {b d : ℂ} (hm : 4*m+1 ≠ 0)
    (hb : u.sinMode 1 1 = c b*(t-1/2))
    (hd : u.sinMode 2 2 = c d*((t-1/2)^2-(c m+1/4)/2)) :
    Equations (params u) (-Complex.I*u.n*r) (jets u.n (-Complex.I*u.n*r) (orbitData a v m b d)) :=
  (orbit_model h hm hb hd).rows

end
end QS.ClockCurve.Rational
