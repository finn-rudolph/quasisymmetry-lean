module

public import QS.Proofs.TransverseEndChoose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An exact jet identity before the signed weight test. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable {z : Jet F} {I : F}

theorem Flow.restoreSpin (h : Flow z) (im : I^2 = -1) (n : ℕ) :
    z.D^[n] z.T = -I * (z.D^[n] z.p - z.D^[n] (z.minus I)) := by
  rw [h.minus_iter im]
  linear_combination (z.D^[n] z.T) * im

end

end QS.RankTransverse.V
