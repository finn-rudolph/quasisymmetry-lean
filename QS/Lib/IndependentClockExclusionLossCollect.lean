module

public import QS.Lib.IndependentClockExclusionLossAction
import Mathlib.Tactic.Ring

/-! Isolate the entire second pair in Q, C and M, without dropping
its opposite polarization. Use the same explicit H powers at every
limiting speed. -/

@[expose] public section

namespace QS.ClockExclusion.Harmonic

open Cert RowLift

noncomputable section

def onlySecond (p : CPoly) := p.filter (fun v => decide (second v.2 = 1))

theorem second_q : onlySecond jet_Q2_0 = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro v hv
  have hh := q_support v hv
  unfold shape at hh
  simp only [decide_eq_true_eq]
  omega

theorem second_c : onlySecond jet_C_0 = part second 3 3 jet_C_0 := by
  apply List.filter_congr
  intro v hv
  have hh := c_support v hv
  unfold shape at hh
  by_cases he : second v.2 = 1
  · have hl : loss 3 v.2 = 3 := by omega
    simp [he,hl]
  simp [he]

variable {K : Type*} [CommRing K] (H : K) (z : ℕ → K)

theorem second_m (p : CPoly) (he : ∀ v ∈ p, second v.2 = 1 →
    loss 2 v.2 = 2 ∨ loss 2 v.2 = 3 ∨ loss 2 v.2 = 4 ∨ loss 2 v.2 = 6) :
    row H z 2 (onlySecond p) =
      row H z 2 (part second 2 2 p) + row H z 2 (part second 2 3 p) +
      row H z 2 (part second 2 4 p) + row H z 2 (part second 2 6 p) := by
  induction p with
  | nil => simp [row,onlySecond,part]
  | cons v p ih =>
    simp only [List.forall_mem_cons] at he
    specialize ih he.2
    unfold onlySecond part row at ih ⊢
    by_cases hs : second v.2 = 1
    · rcases he.1 hs with hl|hl|hl|hl <;>
        simp only [List.filter_cons,hs,hl,decide_true,Bool.true_and,↓reduceIte,
          List.map_cons,List.sum_cons] <;> norm_num <;> rw [ih] <;> ring
    simpa only [List.filter_cons,hs,decide_false,Bool.false_and,Bool.false_eq_true,
      ↓reduceIte] using ih

end
end QS.ClockExclusion.Harmonic
