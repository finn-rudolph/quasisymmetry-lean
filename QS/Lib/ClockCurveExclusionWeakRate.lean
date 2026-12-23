module

public import QS.Lib.ClockCurveExclusionWeakEnd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Combine regular and weak zeros. The only use of the affine
identity here is at a weak zero on the exceptional quadratic. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries

variable {u : Curve} {r a v b d : ℂ}

theorem FiniteOrd.mixed (h : u.FiniteOrd) (hp : u.NoPole) (ho : u.Clean) :
    Ordinary u.z u.cross := fun w hw => (h.control hp ho w hw).mixed

theorem SpinTop.rates (h : u.SpinTop r a v b) (ha : ¬u.present 1 1) (hb : u.B = 0)
    (hc : u.CrossLinear) (hp : u.NoPole) (ho : u.Clean) (hd : u.FiniteOrd) : u.RatesOrd := by
  refine ⟨fun w hw => (hd.control hp ho w hw).rate,?_⟩
  intro w hw
  have hm := hd.control hp ho w hw
  rcases hm.slope with he | ⟨hk,he,hg⟩
  · exact he
  obtain ⟨d,hs,_⟩ := h.constant ho
  rw [spinDef] at hs
  have hf : u.f ∈ w.reg := w.reg.mul_mem (ofNat_mem w.reg 2) (ho.2 w hw)
  by_cases hs' : w.small (u.offset b)
  · have hh := hk.sub ((hs'.mul hs'.regular).mul (w.const a))
    rw [← pow_two,mul_comm _ (c a),hs] at hh
    rw [hh.const_zero,map_zero] at hs
    have he' : Weak u w a b :=
      ⟨h.na,hk,hf,ho.A_ord w hw,he,hg,sub_eq_zero.mp hs⟩
    exact (he'.excluded ha hb hc).elim
  have h₁ := w.inv_mem (le_of_not_gt fun hz => hs' (Or.inr hz))
  have hh := congrArg (derivative ℂ) hs
  have hr : derivative ℂ (u.offset b) = derivative ℂ u.f := by
    change derivative ℂ (u.f-c b) = _
    rw [map_sub,derivative_C,sub_zero]
  rw [map_sub,derivative_mul,derivative_C,derivative_pow,hr,derivative_C] at hh
  push_cast at hh
  have hx : derivative ℂ u.K = c (2*a)*u.offset b*derivative ℂ u.f := by
    rw [map_mul,map_ofNat]
    linear_combination hh
  have hn := (map_ne_zero c).mpr (mul_ne_zero two_ne_zero h.na)
  have hn' : u.offset b ≠ 0 := fun he' => hs' (Or.inl he')
  have hy := w.reg.mul_mem (w.div_const hm.rate (2*a)) h₁
  rw [hx] at hy
  convert hy using 1
  field_simp

end QS.ClockCurve.Curve
