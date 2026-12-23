module

public import QS.Lib.ClockEndBalanceCoupledPilot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Leading limits of the polarized phase differences on the
positive branch. The second phase can only survive at speed 2/3. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Coupled

open ActiveClock LaurentSeries

noncomputable section

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b : ℂ}

theorem zero {x : Ser} (h : w.small x) : AtValue w x 0 := by rw [AtValue,map_zero,sub_zero]; exact h

structure Waves (w : EndPlace u) (t b : ℂ) : Prop where
  fm : w.small (leadM u * first u)
  fn : w.small (leadN u * first u)
  snd : AtValue w (second u) (-3*u.n*t*b/2)
  oth : AtValue w (other u) (-3*Complex.I*u.n*t*b/2)

namespace Data

variable (h : Data w s t a b)
include h

theorem tilt_residue (hs : s = 1) (hr : w.index u.k ≤ 2) :
    ∃ z : ℂ, AtValue w (u.tiltCorrection u.k) z ∧
      Complex.I*(w.index u.k-2)*z+2*t = 0 := by
  subst s
  have hc := w.correction_bound h.sign.hk h.sign.growing u.nk u.state.1 h.sign.hk.le
    h.spin.regular (by linarith)
  obtain ⟨z,hz⟩ := w.regular_value (EndPlace.correction_mem u.state.1) hc
  have hd := w.drift_val h.sign.growing u.nk u.state.1
  have hh := (hz.D (EndPlace.correction_mem u.state.1)).sub (hd.mul hz)
  rw [correction_D u u.nk] at hh
  have hk : AtValue w (u.K⁻¹*u.k⁻¹) 0 := by
    rw [AtValue,map_zero,sub_zero]
    exact (w.inv_K h.sign.hk).mul (w.inv_mem h.sign.hk.le)
  have hm := ((AtValue.fixed w (2*u.n)).mul h.spin).sub (((AtValue.fixed w u.n).pow 2).mul hk)
  rw [map_mul,map_ofNat,mul_zero,sub_zero] at hm
  have he := hm.unique hh
  simp only [EndPlace.rate,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] at he
  refine ⟨z,hz,?_⟩
  apply mul_left_cancel₀ u.nn
  linear_combination he

theorem other_val {d : ℂ} (hd : AtValue w (second u) d) :
    AtValue w (other u) (Complex.I*d) := by
  have he := (AtValue.fixed w Complex.I).mul hd
  have hr := (w.inv_K h.sign.hk).mul (w.return_mode (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2))
  have hv := hr.mul (w.reg.sub_mem (w.reg.mul_mem h.sign.hx.regular (w.const u.n⁻¹)) (w.const Complex.I))
  unfold AtValue second at he
  rw [AtValue,other]
  convert hv.add he using 1
  rw [map_inv₀]
  have hK := u.nK
  have hn := u.cn
  field_simp
  linear_combination u.cosMode 2 2*c u.n*ci_sq

theorem first_val {z : ℂ} (hz : AtValue w (u.tiltCorrection u.k) z) :
    AtValue w (first u) (-Complex.I*z*a) := by
  have hv := (h.pair.ha.mul hz).mul (AtValue.fixed w u.n⁻¹)
  have hr := (w.small_inv h.sign.hk).mul (w.return_mode (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1))
  have ht := Coupled.zero hr
  convert ht.sub hv using 1
  · rw [first,tiltCorrection,map_mul,map_inv₀]
    have hK := u.nK
    have hn := u.cn
    have hk := u.nk
    field_simp
    ring
  · have hn := u.nn
    field_simp
    ring

theorem second_val {z : ℂ} (hz : AtValue w (u.tiltCorrection u.k) z)
    (hs : Complex.I*(w.index u.k-2)*z+2*t = 0) :
    AtValue w (second u) (-3*u.n*t*b/2) := by
  have hv := (h.pair.hb.mul hz).mul (AtValue.fixed w u.n⁻¹)
  have hr := (w.inv_K h.sign.hk).mul (w.return_mode (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2))
  have ht := Coupled.zero hr
  convert ht.sub hv using 1
  · rw [second,tiltCorrection,map_mul,map_inv₀]
    have hK := u.nK
    have hn := u.cn
    have hk := u.nk
    unfold K
    field_simp
    ring
  · by_cases hb : b = 0
    · simp [hb]
    rw [show w.index u.k = 2/3 by linarith [h.pair.mb hb]] at hs
    push_cast at hs
    have hn := u.nn
    field_simp
    linear_combination -3*u.n*b*hs/2

theorem positive_waves (hs : s = 1) (hr : w.index u.k ≤ 2) : Waves w t b := by
  obtain ⟨z,hz,he⟩ := h.tilt_residue hs hr
  have hf := h.first_val hz
  have hd := h.second_val hz he
  refine ⟨?_,?_,hd,?_⟩
  · have hu := h.coeffM.mul hf
    have hh : 6*u.n^2*t*(3-7*(w.index u.k:ℂ)*s+2*(w.index u.k:ℂ)^2)*(-Complex.I*z*a) = 0 := by
      by_cases ha : a = 0
      · simp [ha]
      rw [show w.index u.k = 1/2 by linarith [h.pair.ma ha],hs]
      push_cast
      ring
    rwa [AtValue,hh,map_zero,sub_zero] at hu
  · have hu := h.coeffN.mul hf
    have hh : Complex.I*u.n^3*t*(144*s-408*(w.index u.k:ℂ)+264*s*(w.index u.k:ℂ)^2-
        48*(w.index u.k:ℂ)^3)*(-Complex.I*z*a) = 0 := by
      by_cases ha : a = 0
      · simp [ha]
      rw [show w.index u.k = 1/2 by linarith [h.pair.ma ha],hs]
      push_cast
      ring
    rwa [AtValue,hh,map_zero,sub_zero] at hu
  · convert h.other_val hd using 1
    ring

end Data

end

end QS.ClockCurve.Curve.Rates.Coupled
