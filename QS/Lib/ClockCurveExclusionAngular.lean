module

public import QS.Lib.ClockCurveExclusionParam
public import QS.Lib.ClockCurveExclusionWaveComplex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The complex angular chart as a rational-function identity. -/

@[expose] public section

namespace QS.ClockCurve.Rational

open Curve ActiveClock TaylorField
open scoped ComplexConjugate

noncomputable section

def complexData (n g t S H D : ℂ) : Data :=
  let w := X₀
  let y := C₀ H/X₀
  let U := C₀ g*w^2+2*(C₀ g+C₀ S)*w+2*C₀ S*(C₀ H+1)+C₀ g+C₀ t+2*(C₀ t+C₀ S)*y+C₀ t*y^2
  let V := -C₀ Complex.I*(C₀ g*w^2+2*C₀ S*w+C₀ t-C₀ t*y^2-2*C₀ S*y-C₀ g)
  { K := U/(C₀ n)^2
    A := V/(C₀ n)^2
    b := (C₀ (A₁ D S g)*w + C₀ (A₁ D S t)*y)/C₀ n
    d := (C₀ (A₂ D g)*w^2 + C₀ (A₂ D t)*y^2)/C₀ n }

variable {u : Curve} {r L : ℂ} (h : u.Chart r L)

theorem angular_model (e : Eigen (Complex.I*u.n) (u.phaseAt r)) (hc : u.Chart r L) :
    Models u e (complexData u.n u.g (conj u.g) (u.S L) (radius r) u.theta) := by
  have hz : u.phaseAt r ≠ 0 := mul_ne_zero ((map_ne_zero c).mpr hc.nr) u.nz
  have hy : atPhase e (C₀ (radius r)/X₀) = laurentConj (u.phaseAt r) := by
    rw [map_div₀,at_X,at_C,← u.phaseProd,mul_div_cancel_left₀ _ hz]
  constructor
  · simp only [complexData, map_div₀ (atPhase e) _ ((C₀ u.n)^2),hy,
      map_add,map_mul,map_pow,map_ofNat,map_one,at_C,at_X]
    change u.angularK r L / c u.n^2 = _
    rw [← hc.sum,mul_div_cancel_left₀ _ (pow_ne_zero _ u.cn)]
  · simp only [complexData,map_div₀ (atPhase e) _ ((C₀ u.n)^2),hy,map_sub,map_neg,
      map_add,map_mul,map_pow,map_ofNat,at_C,at_X]
    change u.angularA r L / c u.n^2 = _
    rw [← hc.diff,mul_div_cancel_left₀ _ (pow_ne_zero _ u.cn)]
  · simp only [complexData,map_div₀ (atPhase e) _ (C₀ u.n),hy,map_mul,map_add,at_C,at_X]
    rw [← hc.one_angular.2,mul_div_cancel_left₀ _ u.cn]
  · simp only [complexData,map_div₀ (atPhase e) _ (C₀ u.n),hy,map_mul,map_add,map_pow,at_C,at_X]
    rw [← hc.two_angular.2,mul_div_cancel_left₀ _ u.cn]

theorem complex_rows (hc : u.Chart r L) :
    Equations (params u) (Complex.I*u.n)
      (jets u.n (Complex.I*u.n) (complexData u.n u.g (conj u.g) (u.S L) (radius r) u.theta)) := by
  have hz : u.phaseAt r ≠ 0 := mul_ne_zero ((map_ne_zero c).mpr hc.nr) u.nz
  exact (angular_model (eigen_of_ne (u.phaseD r) (mul_ne_zero Complex.I_ne_zero u.nn) hz) hc).rows

end

end QS.ClockCurve.Rational
