module

public import QS.Data.MixedArcObstruction2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Combine the first residual and the matrix obstruction checked by
`gen/rank_mixed_projection.py` at the earliest deviation. -/

@[expose] public section

namespace QS.RankMixed.MixedArc.Angular.Point.Branch2

open QS.RankOne QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {p : Germ K} {r θ : ℚ} {L l N g i a t Y u b z j : K} {c : Profile}
  (h : Point p θ c L l N g i a t Y u b)

set_option linter.unusedVariables false

include h

theorem impossible (hu0 : p.Van (u-(U0 c L l N g i a))) (hb0 : p.Van (b-(B0 c L l N g i a))) : False := by
  obtain ⟨r,z,j,hu,hb,hr,hf,hz,hj⟩ := choose_deviations h.mt h.ht h.pos 1
    (by decide) (by decide) hu0 hb0 (regU0 h) (regU1 h) (regU2 h) (regB0 h) (regB1 h) (regB2 h)
  refine obstruction h ⟨hf,turn_eq h hu hb hr hz,torque_eq h hu hb hr hj,?_⟩
    (row_eq h hu hb hr)
  convert h.lead_time hu hb 1 hr using 1
  unfold U0
  push_cast
  ring

end
end QS.RankMixed.MixedArc.Angular.Point.Branch2
