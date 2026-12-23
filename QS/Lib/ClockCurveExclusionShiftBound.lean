module

public import QS.Lib.ClockCurveExclusionShiftWeight
public import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.NormNum

/-! The shifted P4 coordinates have the prescribed bounds at a logarithmic zero of k. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open Pressure ActiveClock MomentField LaurentSeries IntermediateField Tilt

variable {u : Curve} (w : EndPlace u) {j : ℂ} {t : ℚ}

theorem iter_ge {x : Ser} (he : x ∈ u.E) (ho : OrdGe w.o x t) (i : ℕ) :
    OrdGe w.o ((derivative ℂ)^[i] x) t := by
  suffices h : (derivative ℂ)^[i] x ∈ u.E ∧ OrdGe w.o ((derivative ℂ)^[i] x) t from h.2
  induction i with
  | zero => exact ⟨he,ho⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨u.E_closed _ ih.1, w.D_ge ih.1 ih.2⟩

theorem shift_ge (hx : OrdGe w.o (u.shift j) t) (ha : OrdGe w.o (u.cosMode 1 1) (3*t)) :
    ∀ i ∈ Tilt.allowed, OrdGe w.o (env u j i) (Tilt.wtAt t (w.o u.k) i) := by
  intro i hi
  simp only [Tilt.allowed,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range] at hi
  unfold env Tilt.wtAt
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl)|⟨m,hm,rfl⟩
  · norm_num [Tilt.wt]; exact OrdGe.of_eq rfl
  · norm_num [Tilt.wt]; rw [jet_k_inv u.hr u.hs]; exact OrdGe.of_eq (w.law.inv u.nk)
  · norm_num [Tilt.wt]; exact OrdGe.of_eq (by rw [jet_n]; exact w.ord_n)
  · norm_num [Tilt.wt]; rw [jet_n_inv]
    exact OrdGe.of_eq (by change w.o (c u.n)⁻¹ = 0; rw [w.law.inv u.cn, w.ord_n,neg_zero])
  · norm_num [Tilt.wt]; exact ha
  · norm_num [Tilt.wt]
    exact (w.phase_bounds (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)).mp ha
  · rw [ite_eq_right (by omega : 25+m ≠ 0),ite_eq_right (by omega : 25+m ≠ 1),sub_zero]
    split_ifs with ha₁ ha₂ ha₃
    · rw [show Tilt.wt (25+m) = 0 by unfold Tilt.wt; split_ifs <;> omega,Int.cast_zero,zero_mul]
      obtain ⟨a,h⟩ := IntermediateField.mem_bot.mp
        (jet_const ⊥ u.d u.s (25+m) (by omega))
      rw [← h, algebraMap_C]
      exact w.const _
    · rw [show Tilt.wt (25+m) = 0 by unfold Tilt.wt; split_ifs <;> omega,Int.cast_zero,zero_mul]
      exact w.const _
    · rw [show Tilt.wt (25+m) = 1 by unfold Tilt.wt; split_ifs <;> omega,Int.cast_one,one_mul]
      exact w.iter_ge (u.shift_E j) hx _
    · rw [show Tilt.wt (25+m) = 0 by unfold Tilt.wt; split_ifs <;> omega,Int.cast_zero,zero_mul]
      exact w.iter_ge (div_mem (u.E_closed _ u.state.1) u.state.1) w.P_mem _

end QS.ClockCurve.Curve.EndPlace
