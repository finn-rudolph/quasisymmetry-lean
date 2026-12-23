module

public import QS.Lib.ClockCurveExclusionOrdinary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Extract the two regular scalar invariants at ordinary places
from the local charts with zero first pair. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock

variable {u : Curve} {w : Place} {j : ℂ}

theorem ZeroOrd.norm (h : ZeroOrd u w j) : u.G ∈ w.reg := by
  rcases h.choice with hq | ⟨hp,hy,_⟩
  · have hr := w.reg.mul_mem hq (w.reg.sub_mem (w.reg.mul_mem (ofNat_mem w.reg 2) h.scaled)
      (w.reg.mul_mem (w.reg.pow_mem h.low.regular 2) hq))
    convert hr using 1
    have he : c j^2 = -1 := by rw [← map_pow,h.sq,map_neg,map_one]
    have hk := u.nK
    rw [G]
    field_simp
    linear_combination u.Y^2*he
  exact w.reg.add_mem (w.reg.pow_mem hp _) (w.reg.pow_mem hy _)

theorem ZeroOrd.mean (h : ZeroOrd u w j) : u.F ∈ w.reg := by
  have hr := w.reg.add_mem (w.reg.mul_mem
    (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem w.reg 2) (w.const j)) (w.const u.n)) h.tilt)
    (w.reg.mul_mem h.low.regular
      (w.reg.add_mem (w.reg.pow_mem h.tilt 2) (w.reg.pow_mem (w.const u.n) 2)))
  rw [← u.shifted_f h.sq,← map_pow c,f,← map_ofNat c 2,← mul_assoc,← map_mul c] at hr
  have hn : c (u.n^2*2) ≠ 0 := (map_ne_zero c).mpr (mul_ne_zero (pow_ne_zero 2 u.nn) two_ne_zero)
  have hh := w.div_const hr (u.n^2*2)
  rw [mul_div_cancel_left₀ _ hn] at hh
  exact hh

theorem FiniteOrd.bounds (h : u.FiniteOrd) : u.FiniteBounds := by
  intro w hw hk
  rcases h w hw hk with ⟨hu,hx,hp,hy⟩ | ⟨_,hz⟩
  · refine ⟨w.reg.add_mem (w.reg.pow_mem hp _) (w.reg.pow_mem hy _),Or.inl ?_⟩
    have hi : u.K⁻¹ ∈ w.reg := by rw [K,← inv_pow]; exact w.reg.pow_mem (w.inv_mem hu.le) _
    have hh : u.K ∈ w.reg := w.reg.pow_mem (show u.k ∈ w.reg from Or.inr hk) _
    rw [F,← map_ofNat c 2,← map_pow c]
    exact w.div_const (w.reg.add_mem (w.reg.mul_mem hh (w.reg.add_mem w.reg.one_mem
      (w.div_const (w.reg.pow_mem hx _) _))) hi) _
  exact ⟨hz.norm,Or.inl hz.mean⟩

end QS.ClockCurve.Curve
