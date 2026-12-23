module

public import QS.Lib.ClockEndBalanceIndicialRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! At three quarters, the first off-grid mode can be the second
pair or, in its absence, the first pair. In either event Riccati
determines the contribution of both polarization errors to M. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Indicial

open ActiveClock Coupled

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Grid w} {s : ℚ} {t a b x v : ℂ}

structure Early (f : Grid w) (s : ℚ) (t a b x v : ℂ) : Prop extends Axis f s t a b where
  low : w.o f.e < -w.o u.k
  one : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x)
  two : AtValue w (u.cosMode 2 2/(u.K*u.k)/f.e) (Complex.I*u.n^2*(t*v))

namespace Early

variable (h : Early f s t a b x v)
include h

theorem short {m : ℕ} (hm : m ≤ 4) (hs : TransportPairs.slot m m) :
    w.small (u.k⁻¹*(u.sinMode m m+c Complex.I*u.cosMode m m)/f.e) ∧
    w.small (u.K⁻¹*(u.sinMode m m+c Complex.I*u.cosMode m m)/f.e) ∧
    w.small ((u.K*u.k)⁻¹*(u.sinMode m m+c Complex.I*u.cosMode m m)/f.e) := by
  have he : w.small (u.k⁻¹/f.e) := by
    right
    rw [w.law.div (inv_ne_zero u.nk) f.nz,w.law.inv u.nk]
    exact sub_pos.mpr h.low
  have hr := w.return_mode hm hs
  have hi := w.inv_mem f.pole.le
  refine ⟨?_,?_,?_⟩
  · rw [mul_div_right_comm]; exact he.mul hr
  · rw [K,← inv_pow,pow_two,mul_div_right_comm,mul_div_right_comm]
    exact (he.mul hi).mul hr
  rw [mul_inv, mul_comm (u.K⁻¹),mul_div_right_comm,mul_div_right_comm]
  exact (he.mul (w.inv_K f.pole).regular).mul hr

theorem fit : Fit f s t a b x v := by
  refine ⟨h.toAxis,f.lift h.one,f.lift ?_,f.lift h.two,f.lift ?_⟩
  · have hm := h.short (by decide : 1 ≤ 4) (by unfold TransportPairs.slot; decide)
    convert (Coupled.zero hm.2.1).sub ((AtValue.fixed w Complex.I).mul h.one) using 1
    · ring
    · linear_combination u.n*x*Complex.I_sq
  have hm := h.short (by decide : 2 ≤ 4) (by unfold TransportPairs.slot; decide)
  convert (Coupled.zero hm.2.2).sub ((AtValue.fixed w Complex.I).mul h.two) using 1
  · ring
  · linear_combination u.n^2*t*v*Complex.I_sq

theorem tilt_value (hs : s = 1) (hr : w.index u.k = 3/4) :
    AtValue w (u.tiltCorrection u.k) (-8*Complex.I*t/5) := by
  obtain ⟨z,hz,he⟩ := h.branch.fast.coupled.tilt_residue hs (by rw [hr]; norm_num)
  rw [hr] at he
  push_cast at he
  have hh : z = -8*Complex.I*t/5 := by
    linear_combination 4*Complex.I*he/5 + z*Complex.I_sq
  rwa [← hh]

theorem first (hs : s = 1) (hr : w.index u.k = 3/4) :
    AtValue w (Coupled.first u/f.e) (-8*t*x/5) := by
  have hm := h.short (by decide : 1 ≤ 4) (by unfold TransportPairs.slot; decide)
  have hv := (h.one.mul (h.tilt_value hs hr)).mul (AtValue.fixed w u.n⁻¹)
  convert (Coupled.zero hm.1).sub hv using 1
  · rw [Coupled.first,tiltCorrection,map_mul,map_inv₀,K]
    have hn := u.cn
    have he := f.nz
    have hk := u.nk
    field_simp
    ring
  · have hn := u.nn
    field_simp
    linear_combination -8*t*x*Complex.I_sq

theorem second (hs : s = 1) (hr : w.index u.k = 3/4) :
    AtValue w (Coupled.second u/f.e) (-8*u.n*t^2*v/5) := by
  have hm := h.short (by decide : 2 ≤ 4) (by unfold TransportPairs.slot; decide)
  have hv := (h.two.mul (h.tilt_value hs hr)).mul (AtValue.fixed w u.n⁻¹)
  convert (Coupled.zero hm.2.1).sub hv using 1
  · rw [Coupled.second,tiltCorrection,map_mul,map_inv₀,K]
    have hn := u.cn
    have hk := u.nk
    have he := f.nz
    field_simp
    ring
  · have hn := u.nn
    field_simp
    linear_combination -8*u.n*t^2*v*Complex.I_sq

theorem other (hs : s = 1) (hr : w.index u.k = 3/4) :
    AtValue w (Coupled.other u/f.e) (Complex.I*(-8*u.n*t^2*v/5)) := by
  have hm := h.short (by decide : 2 ≤ 4) (by unfold TransportPairs.slot; decide)
  have hv := hm.2.1.mul (w.reg.sub_mem (w.reg.mul_mem h.branch.fast.sign.hx.regular (w.const u.n⁻¹))
    (w.const Complex.I))
  have hh := (AtValue.fixed w Complex.I).mul (h.second hs hr)
  unfold AtValue Coupled.second at hh
  unfold AtValue Coupled.other
  convert hv.add hh using 1
  rw [map_inv₀]
  have hK := u.nK
  have hn := u.cn
  have hf := f.nz
  field_simp
  linear_combination u.cosMode 2 2*c u.n*ci_sq

theorem lower (hs : s = 1) (hr : w.index u.k = 3/4) :
    AtValue w (lowerM u/f.e) (u.n^2*(-54*t^2*x/5 + 48*t^2*v)) := by
  have he := h.branch.fast.coupled.coeffM.mul (h.first hs hr)
  have hp := h.branch.fast.sign.hp
  have ht := (AtValue.fixed w 24).mul (((AtValue.fixed w u.n).mul (h.second hs hr)).add
    (hp.mul (h.other hs hr)))
  have hh := (AtValue.fixed w 0).sub (he.add ht)
  rw [map_zero,map_ofNat] at hh
  rw [hr,hs,EndPlace.rate] at hh
  convert hh using 1
  · have hq := exactM u
    rw [add_assoc] at hq
    rw [eq_neg_of_add_eq_zero_left hq,polarM]
    ring
  · push_cast
    linear_combination 48*u.n^2*t^2*v*Complex.I_sq/5

end Early

end

end QS.ClockCurve.Curve.Rates.Indicial
