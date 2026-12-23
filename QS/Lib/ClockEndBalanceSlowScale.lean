module

public import QS.Lib.ClockEndBalanceSlowSelect
public import QS.Lib.ClockEndBalanceCoupledEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! At the first possible oscillatory exponent the shift of the
first polarization supplies a multiple of the cosine amplitude.
The comparison only uses the leading tilt correction. -/

public section

namespace QS.ClockCurve.Curve.Rates.SlowCase.Limit

open ActiveClock Coupled LaurentSeries

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t x : ℂ} (h : Limit w t)
include h

theorem coupled : Coupled.Data w 1 t 0 0 := ⟨h.signed,h.spin,h.pair,by norm_num⟩

theorem shifted : AtValue w (u.tiltCorrection u.k) (-3*Complex.I*t/2) := by
  obtain ⟨z,hz,he⟩ := h.coupled.tilt_residue rfl (by rw [h.index]; norm_num)
  rw [h.index] at he
  push_cast at he
  have hh : z = -3*Complex.I*t/2 := by
    linear_combination 3*Complex.I*he/4 + z*Complex.I_sq
  rwa [← hh]

theorem short_wave (ho : w.o f.e ≤ w.o u.z-2*w.o u.k) :
    w.small (u.k⁻¹*(u.sinMode 1 1+c Complex.I*u.cosMode 1 1)/f.e) ∧
      w.small (u.K⁻¹*(u.sinMode 1 1+c Complex.I*u.cosMode 1 1)/f.e) := by
  have hr := w.return_mode (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  have he : w.small (u.k⁻¹/f.e) := by
    refine Or.inr ?_
    rw [w.law.div (inv_ne_zero u.nk) f.nz,w.law.inv u.nk]
    linarith [h.clock,h.signed.hk]
  constructor
  · rw [mul_div_right_comm]; exact he.mul hr
  rw [K,← inv_pow,pow_two,mul_div_right_comm,mul_div_right_comm]
  exact (he.mul (w.inv_mem h.signed.hk.le)).mul hr

theorem sine (ho : w.o f.e ≤ w.o u.z-2*w.o u.k)
    (hx : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x)) :
    AtValue w (u.sinMode 1 1/u.K/f.e) (u.n*x) := by
  convert (Coupled.zero (h.short_wave ho).2).sub ((AtValue.fixed w Complex.I).mul hx) using 1
  · ring
  · linear_combination u.n*x*Complex.I_sq

theorem change_first (ho : w.o f.e ≤ w.o u.z-2*w.o u.k)
    (hx : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x)) :
    AtValue w (Coupled.first u/f.e) (-3*t*x/2) := by
  have hv := (hx.mul h.shifted).mul (AtValue.fixed w u.n⁻¹)
  convert (Coupled.zero (h.short_wave ho).1).sub hv using 1
  · rw [Coupled.first,tiltCorrection,map_mul,map_inv₀]
    have hn := u.cn
    have he := f.nz
    have hk := u.nk
    unfold K
    field_simp
    ring
  · have hn := u.nn
    field_simp
    linear_combination -3*t*x*Complex.I_sq

theorem m_shift (ho : w.o f.e ≤ w.o u.z-2*w.o u.k)
    (hx : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x)) :
    AtValue w (lowerM u/f.e) (7*u.n^2*x) := by
  have hj := h.coupled.coeffM.mul (h.change_first ho hx)
  obtain ⟨ha,hb⟩ := inactive_zero u.hr u.hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) h.absent
  have hp : polarM u = 0 := by
    simp [polarM,Coupled.second,other,cosMode,sinMode,ha,hb]
  have he := exactM u
  rw [hp,add_zero] at he
  convert (Coupled.zero (show w.small 0 from Or.inl rfl)).sub hj using 1
  · rw [eq_neg_of_add_eq_zero_left he]
    ring
  · rw [h.index]
    push_cast
    linear_combination 7*u.n^2*x*h.value

end QS.ClockCurve.Curve.Rates.SlowCase.Limit
