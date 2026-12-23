module

public import QS.Lib.ClockCurveExclusionWaveReal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Reality of the orbit parameters implies `24v − 7 ≠ 0` and `4m + 1 ≠ 0`. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

theorem real_of_fixed {a : ℂ} (h : conj a = a) : (a.re:ℂ) = a := by
  have he := congrArg Complex.im h
  simp only [Complex.conj_im] at he
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]
    linarith

theorem mu_real (u : Curve) (hg : conj u.g = u.g) :
    conj u.mu = u.mu := by
  rw [mu,map_div₀,map_mul,map_pow,map_ofNat,hg,u.n_conj]

namespace Orbit

variable {u : Curve} {r a v m : ℂ} {t Z : Ser} (h : u.Orbit r a v m t Z)
include h

theorem v_guard (ha : conj a = a) (hm : conj m = m) :
    24*v-7 ≠ 0 := by
  intro he
  have hq : 576*a^2+119*m^2 = 0 := by
    linear_combination 576*h.quad + m^2*(24*v-17)*he
  rw [← real_of_fixed ha,← real_of_fixed hm] at hq
  have hz : 576*a.re^2+119*m.re^2 = 0 := by exact_mod_cast hq
  have hn := h.na
  rw [← real_of_fixed ha] at hn
  have h₀ := Complex.ofReal_ne_zero.mp hn
  nlinarith [sq_pos_of_ne_zero h₀,sq_nonneg m.re]

theorem fixed_t (ha : conj a = a) (hv : conj v = v) (hm : conj m = m) :
    laurentConj t = t := by
  have he := congrArg laurentConj h.mean
  simp only [map_sub,map_add,map_mul laurentConj,map_ofNat,map_one,conj_c,ha,hv,hm,u.cF] at he
  linear_combination h.mean - he

theorem fixed_Z (hr : conj r = r) (ha : conj a = a) (hv : conj v = v) (hm : conj m = m) :
    laurentConj Z = Z := by
  have he := congrArg laurentConj h.speed
  rw [← derivative_laurentConj,h.fixed_t ha hv hm,h.speed,map_mul laurentConj,conj_c,map_mul (starRingEnd ℂ),
    u.n_conj,hr] at he
  exact mul_left_cancel₀ ((map_ne_zero c).mpr (mul_ne_zero u.nn h.nr)) he.symm

theorem m_guard (hr : conj r = r) (ha : conj a = a) (hv : conj v = v) (hm : conj m = m) :
    4*m+1 ≠ 0 := by
  intro he
  have hc := congrArg c he
  rw [map_add,map_mul,map_ofNat,map_one,map_zero] at hc
  have hz : (2*t-1+2*c Complex.I*Z)*(2*t-1-2*c Complex.I*Z) = 0 := by
    linear_combination 4*h.circle - 4*Z^2*ci_sq + hc
  have hn := mul_ne_zero (mul_ne_zero two_ne ((map_ne_zero c).mpr Complex.I_ne_zero)) h.nz
  rcases mul_eq_zero.mp hz with hz|hz
  all_goals
    have hd := congrArg laurentConj hz
    simp only [map_add,map_sub,map_mul laurentConj,map_one,map_ofNat,map_zero,conj_c,
      Complex.conj_I,map_neg,h.fixed_t ha hv hm,h.fixed_Z hr ha hv hm] at hd
    apply mul_ne_zero two_ne hn
    first | linear_combination hz - hd | linear_combination hd - hz

end Orbit

end QS.ClockCurve.Curve
