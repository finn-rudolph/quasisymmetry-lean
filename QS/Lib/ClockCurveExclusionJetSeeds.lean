module

public import QS.Lib.ClockCurveExclusionFirstTilt
public import QS.Lib.ClockCurveExclusionJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Integer jets of p and Y at full speed. The coefficient of Y follows from the resonant order of
Riccati. -/

public section

namespace QS.ClockCurve.Curve.Expansion

open TaylorField LaurentSeries ActiveClock IntermediateField

variable {u : Curve} {w : EndPlace u} {t r L : ℂ} (h : Expansion w r L t)

include h

theorem speed :
    w.small (u.firstSpeed-c (Complex.I*t*L)) := by
  apply Higher.cancel w.law u.cn (w.trivial _ u.nn)
  have ht : w.small (derivative ℂ (c u.n*u.k+c (t*r)*u.z+c (t*L))) :=
    w.D_gt (add_mem (add_mem (mul_mem (C_mem _ _) u.state.1)
      (mul_mem (C_mem _ _) u.E_z)) (C_mem _ _)) h.curvature
  rw [map_add,map_add,derivative_mul,derivative_C,derivative_mul,derivative_C,u.Dz,
    derivative_C] at ht
  have hr := ht.sub (h.curvature.mul (w.const (Complex.I*u.n)))
  unfold Place.small at hr
  convert hr using 1
  rw [u.speed_D]
  simp only [map_mul]
  ring

theorem tilt_first : w.small (u.tilt+c (2*Complex.I*t)) := by
  simpa only [inv_mul_cancel_left₀ u.nk] using (w.small_inv h.hk).mul h.riccati

theorem jet_x : Jet w u.x (-Complex.I*u.n) (-2*Complex.I*t) := by
  unfold Jet
  convert h.tilt_first using 1
  simp only [tilt,map_mul,map_neg,map_ofNat]
  ring

theorem jet_p : Jet w u.p 0 (Complex.I*t*(L-2)) := by
  unfold Jet
  convert h.speed.add h.tilt_first using 1
  simp only [u.pn,firstSpeed,tilt,map_mul,map_sub,map_ofNat,map_zero]
  ring

theorem speed_small : w.small (u.P-c (Complex.I*u.n)) := by
  have hr := w.reg.add_mem h.speed.regular (w.const (Complex.I*t*L))
  rw [sub_add_cancel] at hr
  simpa only [firstSpeed,inv_mul_cancel_left₀ u.nk] using (w.small_inv h.hk).mul hr

omit h in
theorem next_rate (u : Curve) (t : ℂ) :
    derivative ℂ (u.k*(u.tilt+c (2*Complex.I*t))) =
    (2*u.P+u.x-c Complex.I*c u.n)*(u.k*(u.tilt+c (2*Complex.I*t)))+
    2*c u.n*(u.Y-c t*u.k)-c u.n^2*u.K⁻¹-
    c (2*Complex.I*t)*(u.firstSpeed+u.tilt) := by
  rw [derivative_mul,map_add,u.tilt_D,derivative_C,firstSpeed]
  have hn : derivative ℂ u.k = u.P*u.k := by rw [P,div_mul_cancel₀ _ u.nk]
  rw [hn]
  simp only [map_mul,map_ofNat,K,tilt]
  have hn' := u.nk
  field_simp
  linear_combination 2*c u.n*c t*u.k^3*ci_sq

theorem jet_Y :
    Jet w (u.Y/u.k) t (t^2*(2-L)/u.n) := by
  have hm := w.D_small (mul_mem u.state.1 (add_mem u.tilt_E (C_mem _ _))) h.riccati
  rw [next_rate] at hm
  have hs : w.small (2*u.P+u.x-c Complex.I*c u.n) := by
    convert (h.speed_small.mul (ofNat_mem w.reg 2)).add (h.jet_x.first h.hk) using 1
    simp only [map_mul,map_neg]
    ring
  have hh := ((hm.sub (hs.mul h.riccati)).add
    ((w.inv_K h.hk).mul (w.const (u.n^2)))).add
    ((h.speed.add h.tilt_first).mul (w.const (2*Complex.I*t)))
  have hn := mul_ne_zero two_ne_zero u.nn
  apply Higher.cancel w.law ((map_ne_zero c).mpr hn) (w.trivial _ hn)
  unfold Place.small at hh
  convert hh using 1
  simp only [map_mul,map_pow,map_div₀,map_sub,map_ofNat]
  rw [sub_mul (u.Y/u.k),div_mul_cancel₀ _ u.nk]
  have hn' := u.cn
  field_simp
  linear_combination 2*c t^2*(c L-2)*ci_sq

end QS.ClockCurve.Curve.Expansion
