module

public import QS.Data.MixedArcFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The three leading branches in the high-angle chart. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]


namespace Face

variable {p : Germ K} {L u b : K}

theorem Equations.roots (h : Equations p L u b) :
    (p.Van u ∧ p.Van b) ∨ (p.Van (u+L/2) ∧ p.Van b) ∨
    (p.Van (u+L/4) ∧ p.Van (b+L^2/16)) := by
  have hr := factor_vanish h
  have ha := h.free.reg.add ((p.num 2).prod h.U)
  have hb := h.free.reg.add ((p.num 4).prod h.U)
  rcases vanish_or (h.U.prod ha) hb hr with he|he
  · rcases vanish_or h.U ha he with hu|hu
    · exact .inl ⟨hu,root0 h hu⟩
    · have h1 : p.Van (u+L/2) := by
        convert hu.prod (regular_frac p 2) using 1 <;> ring
      exact .inr (.inl ⟨h1,root1 h h1⟩)
  · have h2 : p.Van (u+L/4) := by
      convert he.prod (regular_frac p 4) using 1 <;> ring
    exact .inr (.inr ⟨h2,root2 h h2⟩)

end Face

end
end QS.RankMixed.MixedArc
