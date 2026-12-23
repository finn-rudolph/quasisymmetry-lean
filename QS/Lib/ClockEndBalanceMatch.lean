module

public import QS.Lib.ClockEndBalanceStationaryEnd
import Mathlib.Tactic.Linarith

/-! Matching cosine and sine coefficients at a fixed clock index. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open ActiveClock

variable {u : Curve} (v : EndPlace u) {j i d : ℕ}

theorem mode_regular (hj : j ≤ 4) (hm : TransportPairs.slot j i) (he : i ≤ d*v.index u.k) :
    u.cosMode j i / u.k^d ∈ v.reg := by
  by_cases ha : u.present j i
  · obtain ⟨hn,ho⟩ := (v.phase_exact hj hm ha).1
    refine Or.inr ?_
    rw [v.law.div hn (pow_ne_zero _ u.nk),ho,v.law.pow u.nk,sub_nonneg]
    rwa [index,← mul_div_assoc,le_div_iff_of_neg v.pole] at he
  rw [cosMode,(inactive_zero u.hr u.hs hj hm ha).1,zero_div]
  exact v.reg.zero_mem

theorem matched_value (hk : v.o u.k < 0) (hj : j ≤ 4) (hm : TransportPairs.slot j i)
    (he : d*v.index u.k = i) (l : ℕ) :
    ∃ a : ℂ, AtValue v (u.cosMode j i/u.k^d) (Complex.I*(u.n^l*a)) ∧
      AtValue v (u.sinMode j i/u.k^d) (u.n^l*a) ∧ (a ≠ 0 ↔ u.present j i) := by
  obtain ⟨a,ha,hb,_⟩ := v.normalized_mode hk hj hm (v.mode_regular hj hm he.ge) l
  refine ⟨a,ha,hb,?_,?_⟩
  · intro hn
    by_contra hp
    rw [cosMode,(inactive_zero u.hr u.hs hj hm hp).1,zero_div] at ha
    have hz : AtValue v 0 0 := by simpa only [map_zero] using AtValue.fixed v 0
    exact (mul_ne_zero Complex.I_ne_zero (mul_ne_zero (pow_ne_zero l u.nn) hn)) (ha.unique hz)
  intro hp hz
  rw [hz,mul_zero,mul_zero] at ha
  exact v.absent_at hj hm ha he hp

end QS.ClockCurve.Curve.EndPlace
