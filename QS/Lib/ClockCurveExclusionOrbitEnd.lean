module

public import QS.Lib.ClockCurveExclusionOrbit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Parametrization and differential consequences. -/

public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField

variable {u : Curve} {r a v m s w : ℂ} {t Z : Ser}

theorem circle_rate (hz : Z ≠ 0) (he : Z^2 = t*(1-t)+c m)
    (hs : derivative ℂ t = c (u.n*r)*Z) :
    2*derivative ℂ Z = c (u.n*r)*(1-2*t) := by
  have hd := congrArg (derivative ℂ) he
  rw [derivative_pow,map_add,derivative_mul,map_sub,derivative_one,derivative_C,hs] at hd
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hd
  apply mul_right_cancel₀ hz
  linear_combination hd

theorem Quadratic.orbit (h : u.Quadratic r a v s w Z) (hm : m = a*(s-2*w)) :
    u.Orbit r a v m (c a*u.offset s + c v) Z := by
  obtain ⟨hw,hs,he⟩ := h.relations hm
  have hw' := congrArg c hw
  have hs' := congrArg c hs
  simp only [map_mul,map_sub,map_neg,map_one,map_ofNat] at hw' hs'
  have hd : derivative ℂ (c a*u.offset s + c v) = c (u.n*r)*Z := by
    rw [map_add,derivative_mul,derivative_C,derivative_C,zero_mul,zero_add,add_zero,h.speed]
  refine ⟨h.nr,h.na,he,h.nz,h.circle hm,hd,circle_rate h.nz (h.circle hm) hd,?_,?_,?_⟩
  · rw [h.shape]
    linear_combination hw'
  · rw [h.angle]
    ring
  · rw [offset]
    linear_combination hs'

namespace Orbit

variable (h : u.Orbit r a v m t Z)
include h

theorem guards : m ≠ 0 ∧ v ≠ 0 ∧ v - 1 ≠ 0 := by
  have he := pow_ne_zero 2 h.na
  rw [h.quad] at he
  simpa only [mul_ne_zero_iff,ne_eq,pow_eq_zero_iff (by decide : 2 ≠ 0),and_assoc] using he

theorem dt : derivative ℂ t ≠ 0 := by
  rw [h.speed]
  exact mul_ne_zero ((map_ne_zero c).mpr (mul_ne_zero u.nn h.nr)) h.nz

theorem denom : t*(t-c v)-c v*c m ≠ 0 := by
  rw [← h.shape]
  exact mul_ne_zero ((map_ne_zero c).mpr h.na) u.nK

theorem x_eq : u.x = c u.n * ((t-c v)*Z) / (t*(t-c v)-c v*c m) := by
  rw [← h.shape,← h.angle,A]
  have ha := (map_ne_zero c).mpr h.na
  have hn := u.cn
  have hk := u.nK
  field_simp

theorem P_eq : 2*c a*u.K*u.P = c (u.n*r)*Z*(2*t-c v) := by
  have he := congrArg (derivative ℂ) h.shape
  rw [derivative_mul,derivative_C,u.DK,map_sub,derivative_mul,map_sub,derivative_C,
    derivative_mul,derivative_C,derivative_C,h.speed] at he
  linear_combination he

theorem p_eq :
    (t*(t-c v)-c v*c m)*u.p =
      c u.n*((1+c r)*(t-c v)+c r*c v/2)*Z := by
  have hp := h.P_eq
  rw [map_mul] at hp
  rw [u.pn, h.x_eq, mul_add,mul_div_cancel₀ _ h.denom,← h.shape]
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  linear_combination hp/2

end Orbit

end QS.ClockCurve.Curve
