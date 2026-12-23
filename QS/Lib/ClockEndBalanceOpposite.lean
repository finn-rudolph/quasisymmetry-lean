module

public import QS.Lib.ClockEndBalanceCoupledEnd
public import QS.Lib.ClockEndBalanceMatch
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Negative orientation at unit speed. The first two oscillators need not
vanish individually. In N + 12 i n M their leading contributions
cancel separately, leaving a nonzero constant. -/

public section

namespace QS.ClockCurve.Curve.Rates.Coupled.Data

open ActiveClock LaurentSeries IntermediateField

variable {u : Curve} {w : EndPlace u} {t : ℂ} (h : Data w (-1) t 0 0)
include h

theorem polar_limit (hr : w.index u.k = 1) (j : ℕ) (hj : j ≤ 4) (hm : TransportPairs.slot j j) :
    ∃ v, AtValue w ((u.sinMode j j-u.x*u.cosMode j j/c u.n)/u.k^j) v := by
  obtain ⟨a,ha,hb,_⟩ := w.matched_value h.sign.hk hj hm (d := j) (by rw [hr,mul_one]) 0
  have he := hb.sub ((h.sign.hx.mul ha).mul (AtValue.fixed w u.n⁻¹))
  refine ⟨u.n^0*a-EndPlace.rate u (-(-1))*(Complex.I*(u.n^0*a))*u.n⁻¹,?_⟩
  convert he using 1
  rw [map_inv₀]
  ring

theorem weak_third (hr : w.index u.k = 1) : AtValue w (j₃ u) 0 := by
  have hh (m : ℕ) (hm : TransportPairs.slot 3 m) (hl : m ≤ 3) :
      AtValue w (u.cosMode 3 m/u.k^4) 0 := by
    have hv := w.mode_regular (by decide) hm (d := 3) (by rw [hr,mul_one]; exact_mod_cast hl)
    apply zero
    convert (w.small_inv h.sign.hk).mul hv using 1
    ring
  have ha := (AtValue.fixed w (-72)).mul
    (hh 1 (by unfold TransportPairs.slot; decide) (by decide))
  have hb := (AtValue.fixed w 216).mul
    (hh 3 (by unfold TransportPairs.slot; decide) (by decide))
  rw [j₃,add_div,mul_div_assoc,mul_div_assoc (c 216)]
  simpa only [mul_zero,zero_add] using ha.add hb

theorem opposite (hc : test = true) (hr : w.index u.k = 1) (ht : t^2 = 13/2) :
    552*u.n^3 = 0 := by
  obtain ⟨x,hx⟩ := h.polar_limit hr 1 (by decide) (by unfold TransportPairs.slot; decide)
  rw [pow_one] at hx
  change AtValue w (first u) x at hx
  obtain ⟨y,hy⟩ := h.polar_limit hr 2 (by decide) (by unfold TransportPairs.slot; decide)
  change AtValue w (second u) y at hy
  have hz := h.other_val hy
  have hp := h.sign.hp
  have hm := (AtValue.fixed w 24).mul (((AtValue.fixed w u.n).mul hy).add (hp.mul hz))
  rw [map_ofNat] at hm
  have hn := (AtValue.fixed w 96).mul
    (((((AtValue.fixed w u.n).pow 2).sub ((AtValue.fixed w 2).mul (hp.pow 2))).add
      (hp.D u.state.2.2.2.2.1)).mul hz |>.sub
      ((((AtValue.fixed w 3).mul (AtValue.fixed w u.n)).mul hp).mul hy))
  simp only [map_ofNat] at hn
  have he := (h.remainderM.add (h.coeffM.mul hx)).add hm
  have hf := ((h.remainderN hc |>.add (h.coeffN.mul hx)).add hn).add (h.weak_third hr)
  erw [show _ = (0:Ser) from exactM u] at he
  erw [show _ = (0:Ser) from exactN u] at hf
  have h₀ := zero (show w.small 0 from Or.inl rfl)
  have h₁ := he.unique h₀
  have h₂ := hf.unique h₀
  have h₃ := h.combined hc
  dsimp only at h₃
  rw [value,core,ht] at h₃
  rw [EndPlace.rate,hr] at h₁ h₂
  rw [hr] at h₃
  push_cast at h₁ h₂ h₃
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (120:ℂ) ≠ 0) Complex.I_ne_zero)
  linear_combination h₂+12*Complex.I*u.n*h₁-h₃+192*Complex.I*u.n^2*y*Complex.I_sq

end QS.ClockCurve.Curve.Rates.Coupled.Data
