module

public import QS.Lib.ClockEndBalanceCoupledWave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Opposite polarization. Below speed one, the scaled index-two
wave would have strictly lower order than the scaled first wave. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Coupled

open ActiveClock MomentField LaurentSeries

noncomputable section

def gap (u : Curve) := c (-Complex.I)-u.x*c u.n⁻¹
def gain (u : Curve) := 24*(c u.n+c Complex.I*u.p)

namespace Data

variable {u : Curve} {w : EndPlace u} {t a b : ℂ} {s : ℚ}

theorem two_terms (h : Data w s t a b) :
    leadM u * gap u * (u.cosMode 1 1/u.k) + gain u * gap u * (u.cosMode 2 2/u.K) ∈ w.reg := by
  have hr := (w.small_inv h.sign.hk).mul (w.return_mode (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1))
  have hs := (w.inv_K h.sign.hk).mul (w.return_mode (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2))
  have hx := w.reg.mul_mem (ofNat_mem w.reg 24) (w.reg.add_mem (w.const u.n)
    (w.reg.mul_mem (w.reg.mul_mem h.sign.hp.regular h.sign.hx.regular) (w.const u.n⁻¹)))
  have he : -lowerM u = leadM u * first u + polarM u := by linear_combination -(exactM u)
  have hy := w.reg.neg_mem h.remainderM.regular
  change -lowerM u ∈ w.reg at hy
  rw [he] at hy
  convert w.reg.sub_mem (w.reg.sub_mem hy (w.reg.mul_mem h.coeffM.regular hr.regular))
    (w.reg.mul_mem hx hs.regular) using 1
  unfold gap gain first polarM second other
  rw [map_neg,map_inv₀]
  have hn := u.cn
  have hk := u.nk
  unfold K
  field_simp
  linear_combination -24*u.p*u.cosMode 2 2*c u.n*ci_sq

variable (h : Data w (-1) t a b)
include h

theorem gap_unit : gap u ≠ 0 ∧ w.o (gap u) = 0 := by
  have ht := (AtValue.fixed w (-Complex.I)).sub (h.sign.hx.mul (AtValue.fixed w u.n⁻¹))
  apply Place.small.unit ht
  have hn := u.nn
  simp only [EndPlace.rate,neg_neg,Rat.cast_one,mul_one,mul_assoc,mul_inv_cancel₀ hn]
  intro he
  exact Complex.I_ne_zero (by linear_combination -he/2)

theorem gain_unit : gain u ≠ 0 ∧ w.o (gain u) = 0 := by
  have ht := (AtValue.fixed w 24).mul ((AtValue.fixed w u.n).add
    ((AtValue.fixed w Complex.I).mul h.sign.hp))
  rw [map_ofNat] at ht
  apply Place.small.unit ht
  apply mul_ne_zero (by norm_num)
  have hr : (w.index u.k:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (w.positive h.sign.hk).ne'
  rw [EndPlace.rate,Rat.cast_sub,Rat.cast_neg,Rat.cast_one]
  convert neg_ne_zero.mpr (mul_ne_zero u.nn hr) using 1
  linear_combination u.n*((w.index u.k:ℂ)+1)*Complex.I_sq

theorem lead_unit (ht : t ≠ 0) : leadM u ≠ 0 ∧ w.o (leadM u) = 0 := by
  apply Place.small.unit h.coeffM
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 u.nn)) ht) ?_
  have hr := w.positive h.sign.hk
  have he : 3-7*w.index u.k*(-1)+2*(w.index u.k)^2 ≠ 0 := by nlinarith [sq_nonneg (w.index u.k)]
  exact_mod_cast he

theorem negative_absent (ht : t ≠ 0) (hr : w.index u.k < 1) :
    ¬u.present 1 1 ∧ ¬u.present 2 2 := by
  have h₁ : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  have h₂ : TransportPairs.slot 2 2 := by unfold TransportPairs.slot; decide
  rw [EndPlace.index,div_lt_iff_of_neg w.pole,one_mul] at hr
  obtain ⟨hs,os⟩ := h.gap_unit
  obtain ⟨ha,oa⟩ := h.lead_unit ht
  obtain ⟨hb,ob⟩ := h.gain_unit
  have ha' := mul_ne_zero ha hs
  have oa' := w.law.mul _ _ ha hs
  rw [oa,os,add_zero] at oa'
  have hb' := mul_ne_zero hb hs
  have ob' := w.law.mul _ _ hb hs
  rw [ob,os,add_zero] at ob'
  have hv := h.two_terms
  have hh : ¬u.present 2 2 := by
    intro hp
    obtain ⟨hn,ho⟩ := (w.phase_exact (by decide) h₂ hp).1
    have hl : OrdGe w.o (u.cosMode 1 1) (w.o u.z) := by
      by_cases hf : u.present 1 1
      · exact OrdGe.of_eq (by simpa using (w.phase_exact (by decide) h₁ hf).1.2)
      exact Or.inl (inactive_zero u.hr u.hs (by decide) h₁ hf).1
    have hu := w.law.ge_mul (OrdGe.of_eq oa') (w.law.ge_div hl u.nk)
    rw [zero_add] at hu
    have hx := w.law.ge_sub ((w.mem.mp hv).mono (sub_nonpos.mpr hr.le)) hu
    rw [add_sub_cancel_left] at hx
    have hm := (w.cancel hb' ob' hx).resolve_left (div_ne_zero hn u.nK)
    rw [w.law.div hn u.nK,ho,K,w.law.pow u.nk,Nat.cast_ofNat] at hm
    linarith
  refine ⟨?_,hh⟩
  have hc : u.cosMode 2 2 = 0 := (inactive_zero u.hr u.hs (by decide) h₂ hh).1
  rw [hc,zero_div,mul_zero,add_zero] at hv
  intro hp
  obtain ⟨hn,ho⟩ := (w.phase_exact (by decide) h₁ hp).1
  have hm := (w.cancel ha' oa' (w.mem.mp hv)).resolve_left (div_ne_zero hn u.nk)
  rw [w.law.div hn u.nk,ho,Nat.cast_one,one_mul] at hm
  linarith

end Data

end

end QS.ClockCurve.Curve.Rates.Coupled
