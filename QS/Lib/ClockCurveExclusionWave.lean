module

public import QS.Lib.ClockCurveExclusionSpinEnd
public import QS.Lib.ClockCurveExclusionPrincipal
public import QS.Lib.ClockCurveExclusionReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! A signed-frequency formula for both phases. In the real chart,
the parameter v=1−L/2 also occurs in the spin difference `spinDiff (-1) (center L)` at zero
forcing. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open Pressure TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def radius (r : ℂ) := r*conj r
def center (L : ℂ) := 1-L/2
def depth (r : ℂ) := (radius r - 1)/4
def mu := u.n^2/(16*u.g)
def wave (r : ℂ) := (2+u.phaseAt r + laurentConj (u.phaseAt r))/4
def quadWave (r : ℂ) := -c Complex.I*(u.phaseAt r - laurentConj (u.phaseAt r))/4

theorem phaseStar (r : ℂ) :
    laurentConj (u.phaseAt r) = c (conj r)*u.z⁻¹ := by
  rw [phaseAt,map_mul,conj_c,u.phase.star]

theorem phaseProd (r : ℂ) :
    u.phaseAt r * laurentConj (u.phaseAt r) = c (radius r) := by
  rw [u.phaseStar,phaseAt,radius,map_mul]
  field_simp [u.nz]

theorem phaseD (r : ℂ) :
    derivative ℂ (u.phaseAt r) = c (Complex.I*u.n)*u.phaseAt r := by
  rw [phaseAt,derivative_mul,derivative_C,u.Dz]
  ring

theorem phaseDstar (r : ℂ) :
    derivative ℂ (laurentConj (u.phaseAt r)) =
    -c (Complex.I*u.n)*laurentConj (u.phaseAt r) := by
  rw [derivative_laurentConj,u.phaseD,map_mul,conj_c,map_mul,Complex.conj_I,u.n_conj,
    neg_mul,map_neg]

theorem phase_pair {j m : ℕ} {r b : ℂ} (hj : j ≤ 4) (hm : TransportPairs.slot j m)
    (h : u.n * u.amp j m = Complex.I*b*r^m) :
    c u.n*u.cosMode j m = c Complex.I*(c b*u.phaseAt r^m-
      c (conj b)*laurentConj (u.phaseAt r)^m) ∧
    c u.n*u.sinMode j m = c b*u.phaseAt r^m+
      c (conj b)*laurentConj (u.phaseAt r)^m := by
  have hc := congrArg (starRingEnd ℂ) h
  rw [map_mul,u.n_conj,map_mul,map_mul,Complex.conj_I,map_pow] at hc
  have h₁ := congrArg c h
  have h₂ := congrArg c hc
  have hp := u.plus hj hm
  have hn := u.minus hj hm
  rw [u.phaseStar,phaseAt]
  simp only [map_mul,map_ofNat,map_neg,map_pow,mul_pow] at h₁ h₂ hp hn ⊢
  constructor <;> apply mul_left_cancel₀ two_ne
  · linear_combination c u.n*hp + c u.n*hn + 2*u.z^m*h₁ + 2*(u.z⁻¹)^m*h₂
    -- both hp and hn are normalized by 2
  · apply mul_left_cancel₀ ((map_ne_zero c).mpr Complex.I_ne_zero)
    linear_combination c u.n*hp - c u.n*hn + 2*u.z^m*h₁ - 2*(u.z⁻¹)^m*h₂

theorem waveD (r : ℂ) :
    derivative ℂ (u.wave r) = c (u.n*(-1))*u.quadWave r := by
  have h₄ : (4:Ser) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero c).mpr (show (4:ℂ) ≠ 0 by norm_num)
  rw [wave,quadWave,div_eq_mul_inv,derivative_mul,derivative_inv h₄,
    map_add,map_add, u.phaseD, u.phaseDstar]
  have hd (n : ℕ) : derivative ℂ (n:Ser) = 0 := by
    rw [← map_natCast c,derivative_C]
  rw [show derivative ℂ 2 = 0 by simpa using hd 2,
    show derivative ℂ 4 = 0 by simpa using hd 4]
  simp only [map_mul,map_neg,map_one]
  ring

theorem wave_circle (r : ℂ) :
    u.quadWave r^2 = u.wave r*(1-u.wave r)+c (depth r) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  rw [wave,quadWave,depth,map_div₀,map_sub,map_one,map_ofNat,← u.phaseProd]
  linear_combination ((u.phaseAt r-laurentConj (u.phaseAt r))^2/16)*ci_sq

end

end QS.ClockCurve.Curve
