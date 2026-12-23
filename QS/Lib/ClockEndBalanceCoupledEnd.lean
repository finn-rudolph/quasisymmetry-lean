module

public import QS.Lib.ClockEndBalanceCoupledLimit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Separate the two direct third harmonics at weight four and
record the possible coefficient matches. -/

public section

namespace QS.ClockCurve.Curve.Rates.Coupled.Data

open ActiveClock MomentField

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b : ℂ} (h : Data w s t a b)
include h

theorem result (hc : test = true) (hw : Waves w t b) : ∃ l m, Result w s t a b l m := by
  have hv := h.leading hc hw
  have hg := hv.regular
  rw [j₃,w.mem,w.norm_ge,zero_add] at hg
  obtain ⟨hl,hm⟩ := w.each_third hg
  have h₁ : u.cosMode 3 1/u.k^4 ∈ w.reg := by rwa [w.mem,w.norm_ge,zero_add]
  have h₂ : u.cosMode 3 3/u.k^4 ∈ w.reg := by rwa [w.mem,w.norm_ge,zero_add]
  obtain ⟨l,ha,_,he⟩ := w.normalized_mode h.sign.hk (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 1) h₁ 3
  obtain ⟨m,hb,_,hf⟩ := w.normalized_mode h.sign.hk (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3) h₂ 3
  refine ⟨l,m,ha,hb,by simpa using he,by simpa using hf,?_⟩
  have hh := ((AtValue.fixed w (-72)).mul ha).add ((AtValue.fixed w 216).mul hb)
  rw [j₃,add_div,mul_div_assoc,mul_div_assoc (c 216)] at hv
  have hx := hh.unique hv
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (pow_ne_zero 3 u.nn))
  linear_combination hx

end QS.ClockCurve.Curve.Rates.Coupled.Data
