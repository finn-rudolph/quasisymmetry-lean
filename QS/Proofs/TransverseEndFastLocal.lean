module

public import QS.Proofs.TransverseEndForceFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The fast test at one place, without using any global algebraicity. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}
theorem PlaceData.fastLocal {u : F} {θ σ : ℚ} (p : PlaceData z o J u θ σ) (h : Correct z)
    (hk : o z.K < 0) (x : OrdGe o z.X 0) (l : ¬ OrdGe o (z.p-z.X) 0) :
    (z.c.e = 2 ∨ z.c.e = 23/8) ∧ OrdGe o z.T 0 ∧ θ = -o z.K/2 ∧ Higher o z.X 0 := by
  obtain ⟨h2,h4,t,r,a,_,E,f,c,s,X,Y,T,A,B,Z,g⟩ := p.fastProfile h hk x l
  exact ⟨g.coefficient h h4 (by linarith),t,r,a⟩

end

end QS.RankTransverse.V
