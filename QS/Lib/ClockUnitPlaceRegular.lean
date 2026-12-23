module

public import QS.Lib.ClockUnitPlaceFraction
public import QS.Lib.ClockUnitPlaceInteger
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Compare the two possible corrections in the valuation ring. The smaller
order, if below ord s, would give a nonzero solution of the fractional system. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

namespace Tuned

variable {j : ℂ} {w : Sample u v} (e : Tuned w j) (hc : Lift.Checks)

include e hc

theorem corrections :
    (u.k-c w.k)/S u ∈ v.reg ∧ component u j / S u / S u ∈ v.reg := by
  let x := u.k-c w.k
  let y := component u j / S u
  change x/S u ∈ v.reg ∧ y/S u ∈ v.reg
  by_contra hb
  have hn : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    rw [h.1,h.2,zero_div] at hb
    exact hb ⟨v.reg.zero_mem,v.reg.zero_mem⟩
  have hx : x ∈ u.E := sub_mem u.state.1 (memC u _)
  have hy : y ∈ u.E := div_mem (component_mem u j) (s_mem u)
  obtain ⟨r,hr,h₀,hx',hy'⟩ := scale_pair v x y hn
  have hd : r ∈ u.E ∧ v.small r := by
    rcases hr with rfl | rfl
    · exact ⟨hx,w.kv⟩
    · exact ⟨hy,e.qs⟩
  have ho : v.o r < v.o (S u) := by
    by_contra! h
    have hh := div_reg e.ns h
    apply hb
    simpa only [← mul_div_assoc,div_mul_cancel₀ _ h₀] using
      And.intro (v.reg.mul_mem hx' hh) (v.reg.mul_mem hy' hh)
  let m := v.o r / w.θ
  have he : Variation w j r m false :=
    ⟨e,⟨e.ns,h₀,e.ss,hd.2,At.zero.mpr (div_small h₀ ho)⟩,hd.1,
      (div_mul_cancel₀ _ w.pos.ne').symm,by simp⟩
  have hm : m < 1 := by rw [e.os] at ho; exact (div_lt_one w.pos).mpr ho
  obtain ⟨a,ha⟩ := w.toChart.residue (div_mem hx hd.1) hx'
  obtain ⟨b,hb'⟩ := w.toChart.residue (div_mem hy hd.1) hy'
  have ha' : First v r u.k w.k (w.k*(a/w.k)) := by rw [mul_div_cancel₀ _ w.nk]; exact ha
  obtain ⟨hu,hv⟩ := he.flat hc hm ha' hb'
  exact (div_ne_zero ((pair_nz hr h₀ ha hb').resolve_right (not_not.mpr hv)) w.nk) hu

theorem profiles : u.B = 0 ∧ u.C₂₁ = 0 := by
  have he : Variation w j (S u) 1 true := by
    refine ⟨e,⟨e.ns,e.ns,e.ss,e.ss,?_⟩,s_mem u,by rw [one_mul,e.os],fun _ => rfl⟩
    rw [div_eq_mul_inv]
    exact at_self _ e.ns
  obtain ⟨hk,hq⟩ := e.corrections hc
  obtain ⟨a,ha⟩ := w.toChart.residue (div_mem (sub_mem u.state.1 (memC u _)) (s_mem u)) hk
  obtain ⟨b,hb⟩ := w.toChart.residue (div_mem (div_mem (component_mem u j) (s_mem u)) (s_mem u)) hq
  exact he.integer hc (U := a/w.k) (by rw [mul_div_cancel₀ _ w.nk]; exact ha) hb

end Tuned

end

end QS.ClockCurve.Curve.UnitPlace
