module

public import QS.Lib.ClockEndBalanceMatchedBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The response of the matched second mode and of the Riccati
correction. All amplitudes are taken in units of the growing phase. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial.Trial

open ActiveClock LaurentSeries IntermediateField TaylorField

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t a b v j : ℂ}
variable (h : Trial f t a b v j)
include h

theorem interval : -1 ≤ w.index f.e ∧ w.index f.e < 0 := by
  have hr := h.match₂.hr
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hr
  refine ⟨?_,div_neg_of_pos_of_neg f.pos w.pole⟩
  rw [EndPlace.index,le_div_iff_of_neg w.pole]
  linarith [h.early]

theorem tilt : f.Has u.x (EndPlace.rate u (-1)) 0 := by
  convert h.corr.step.sub (f.const (Complex.I*u.n)) using 1
  · rw [tiltCorrection,K,map_mul]
    have hk := u.nk
    field_simp
    ring
  · simp [EndPlace.rate]
  · ring

theorem riccati : ((w.index f.e:ℂ)+4/3)*j + 3*a/2 + 2*b = 0 := by
  have hd := h.corr.D (EndPlace.correction_mem u.state.1) h.rate
  have hy := (h.rate.add h.tilt).sub (f.const (Complex.I*u.n))
  have hh := hd.sub (hy.mul h.corr)
  have hs : u.P+u.x-c (Complex.I*u.n) = u.drift u.k := by
    rw [drift,show derivative ℂ u.k/u.k = u.P from rfl]
    ring
  rw [hs,correction_D u u.nk] at hh
  have hi := (f.const 1).step.step.step
  have hv := (((f.const 2).mul (f.const u.n)).mul h.spin).sub
    (((f.const u.n).mul (f.const u.n)).mul hi)
  rw [map_one,one_mul,← pow_two,← pow_two,inv_pow,map_ofNat] at hv
  have hz := hh.unique hv
  rw [Grid.speed,h.match₂.hr,EndPlace.rate,EndPlace.rate,EndPlace.rate] at hz
  push_cast at hz
  apply mul_left_cancel₀ (mul_ne_zero u.nn h.match₂.fast.nt)
  linear_combination -hz + u.n*t*(((w.index f.e:ℂ)+4/3)*j+3*a/2)*Complex.I_sq

theorem back : f.Has ((u.sinMode 2 2+c Complex.I*u.cosMode 2 2)/u.K) 0 0 := by
  have hh : w.small (u.K⁻¹/f.e) := by
    right
    rw [w.law.div (inv_ne_zero u.nK) f.nz,w.law.inv u.nK,K,w.law.pow u.nk,Nat.cast_ofNat]
    linarith [h.early,f.pole]
  have ht := hh.mul (w.return_mode (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2))
  apply f.lift
  convert Coupled.zero ht using 1
  ring

theorem vsin : f.Has (u.sinMode 2 2/(u.K*u.k)) (u.n^2*(5*t/18)) (u.n^2*(t*v)) := by
  convert h.back.step.sub ((f.const Complex.I).mul h.vcos) using 1
  · ring
  · linear_combination 5*u.n^2*t*Complex.I_sq/18
  · linear_combination u.n^2*t*v*Complex.I_sq

theorem frequency : 6*(w.index f.e:ℂ)*v+5*a = 0 := by
  have hm : TransportPairs.slot 2 2 := by unfold TransportPairs.slot; decide
  have ht : derivative ℂ (u.cosMode 2 2) = -c (2*u.n)*u.sinMode 2 2 := by
    have ht := (oscillator_D u.hr u.hs (by decide) hm).1
    rw [Nat.cast_ofNat] at ht
    exact ht
  have hc := div_mem (u.modes (by decide) hm).1 (mul_mem (pow_mem u.state.1 2) u.state.1)
  have hd := h.vcos.D hc h.rate
  have ho := ((f.const (-2*u.n)).mul h.vsin).sub (((f.const 3).mul h.rate).mul h.vcos)
  have he : derivative ℂ (u.cosMode 2 2/(u.K*u.k)) =
      c (-2*u.n)*(u.sinMode 2 2/(u.K*u.k))-c 3*u.P*(u.cosMode 2 2/(u.K*u.k)) := by
    rw [div_eq_mul_inv,derivative_mul,derivative_inv (mul_ne_zero u.nK u.nk),ht,
      derivative_mul,u.DK,P,K]
    have hk := u.nk
    simp only [map_mul,map_neg,map_ofNat]
    field_simp
    ring
  rw [he] at hd
  have hz := hd.unique ho
  rw [Grid.speed,h.match₂.hr,EndPlace.rate,EndPlace.rate] at hz
  push_cast at hz
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 u.nn) h.match₂.fast.nt)
  linear_combination -6*hz + u.n^3*t*(6*(w.index f.e:ℂ)*v+5*a+12*v)*Complex.I_sq

end QS.ClockCurve.Curve.Rates.Indicial.Trial
