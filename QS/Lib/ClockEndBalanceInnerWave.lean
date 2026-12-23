module

public import QS.Lib.ClockEndBalanceInnerBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Riccati determines the leading tilt correction at the spin
scale. Thus the second pair contributes at the even order, while
the first polarization error is still too small. -/

public section

namespace QS.ClockCurve.Curve.Rates.Band

open ActiveClock LaurentSeries Coupled

variable {u : Curve} {w : EndPlace u} {f : Grid w} {a x j : ℂ}

theorem Fixed.tilt (h : Fixed w) : AtValue w (u.tiltCorrection u.Y) (-2*Complex.I) := by
  have he := u.state.2.2.2.2.2
  have hy := h.base.ny
  have hh : AtValue w (u.Y/u.Y) 1 := by rw [div_self hy]; simpa using AtValue.fixed w 1
  have hc := w.correction_bound h.base.sign.hk h.base.sign.growing hy he h.base.pole.le
    hh.regular (by rw [h.hr,h.hy]; norm_num)
  obtain ⟨z,hz⟩ := w.regular_value (EndPlace.correction_mem he) hc
  have hd := w.drift_val h.base.sign.growing hy he
  have ht := (hz.D (EndPlace.correction_mem he)).sub (hd.mul hz)
  rw [correction_D u hy] at ht
  have hk : AtValue w (u.K⁻¹*u.Y⁻¹) 0 :=
    Coupled.zero ((w.inv_K h.base.sign.hk).mul (w.inv_mem h.base.pole.le))
  have hm := ((AtValue.fixed w (2*u.n)).mul hh).sub (((AtValue.fixed w u.n).pow 2).mul hk)
  rw [map_mul,map_ofNat,mul_zero,sub_zero] at hm
  have hev := hm.unique ht
  rw [h.hr,h.hy,EndPlace.rate] at hev
  push_cast at hev
  have hl : -2*Complex.I = z := by
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero u.nn)
    linear_combination hev-2*u.n*Complex.I_sq
  rwa [hl]

namespace Fit

variable (h : Fit f a x j)
include h

theorem short_first : AtValue w (Coupled.first u/f.e) 0 := by
  have hr := h.early_zero.mul (w.return_mode (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1))
  have hh := ((h.hcos.mul h.fix.tilt).mul h.fix.base.coupled.spin).mul (AtValue.fixed w u.n⁻¹)
  rw [mul_zero,zero_mul] at hh
  convert (Coupled.zero hr).sub hh using 1
  · rw [Coupled.first,tiltCorrection,map_mul,map_inv₀,K]
    have hy := h.fix.base.ny
    have hn := u.cn
    have hk := u.nk
    have hf := f.nz
    field_simp
    ring
  · ring

theorem second : AtValue w (Coupled.second u/f.e) (-u.n*j/2) := by
  have hm := h.short (by decide : 2 ≤ 4) (by unfold TransportPairs.slot; decide)
  have hv := ((h.fix.base.pair.hb.mul h.fix.tilt).mul h.gain).mul (AtValue.fixed w u.n⁻¹)
  convert (Coupled.zero hm).sub hv using 1
  · rw [Coupled.second,tiltCorrection,e,map_mul,map_inv₀,K]
    have hy := h.fix.base.ny
    have hn := u.cn
    have hk := u.nk
    have hf := f.nz
    field_simp
    ring
  · have hn := u.nn
    field_simp
    linear_combination -4*u.n*j*Complex.I_sq

theorem other : AtValue w (Coupled.other u/f.e) (Complex.I*(-u.n*j/2)) := by
  have hm := h.short (by decide : 2 ≤ 4) (by unfold TransportPairs.slot; decide)
  have hv := hm.mul (w.reg.sub_mem (w.reg.mul_mem h.fix.base.sign.hx.regular (w.const u.n⁻¹))
    (w.const Complex.I))
  have hh := (AtValue.fixed w Complex.I).mul h.second
  unfold AtValue Coupled.second at hh
  unfold AtValue Coupled.other
  convert hv.add hh using 1
  rw [map_inv₀]
  have hK := u.nK
  have hn := u.cn
  have hf := f.nz
  field_simp
  linear_combination u.cosMode 2 2*c u.n*ci_sq

theorem pressure : AtValue w u.p (-Complex.I*u.n/4) := by
  have hp := h.fix.base.sign.hp
  rw [h.fix.hr,EndPlace.rate] at hp
  convert hp using 1
  push_cast
  ring

theorem polarM : f.Has (Coupled.polarM u) 0 (-15*u.n^2*j) := by
  apply f.lift
  have ht := (AtValue.fixed w 24).mul (((AtValue.fixed w u.n).mul h.second).add
    (h.pressure.mul h.other))
  rw [map_ofNat] at ht
  convert ht using 1
  · unfold Coupled.polarM; ring
  · linear_combination -3*u.n^2*j*Complex.I_sq

theorem polarN : f.Has (Coupled.polarN u) 0 (-90*Complex.I*u.n^3*j) := by
  apply f.lift
  have he := (((AtValue.fixed w u.n).pow 2).sub ((AtValue.fixed w 2).mul (h.pressure.pow 2))).add
    (h.pressure.D u.state.2.2.2.2.1)
  have ht := (AtValue.fixed w 96).mul ((he.mul h.other).sub
    ((((AtValue.fixed w 3).mul (AtValue.fixed w u.n)).mul h.pressure).mul h.second))
  rw [map_ofNat,map_ofNat,map_ofNat] at ht
  convert ht using 1
  · unfold Coupled.polarN; ring
  · linear_combination -6*Complex.I*u.n^3*j*Complex.I_sq

end Fit

end QS.ClockCurve.Curve.Rates.Band
