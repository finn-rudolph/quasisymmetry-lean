module

public import QS.Proofs.TransverseEndDefectData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Leading spin derivative on the regular defect branch. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

structure FastSpin (z : Jet F) (s : Scale o z.K E) (J : F)
    (X Y T A B : E) (a : ℚ) (Z : E) : Prop extends FastData z s J 0 Y T 0 A B where
  strong : s.Top z.X (-3) X
  drift : s.Top (z.D z.T) (a-1) Z

namespace FastSpin
variable {Z : E} (f : FastSpin z s J X Y T A B a Z)
include f

theorem extra (n : ℕ) : s.Top (z.D^[n] (z.D z.X)) (-3+(n+1:ℕ)*1)
    (nominal 1 (-3) Y X (n+1)) := by
  simpa only [Function.iterate_succ_apply] using f.data.jets f.data.X f.strong (n+1)

theorem dt (n : ℕ) : s.Top (z.D^[n+1] z.T) (a-1+n*1) (nominal 1 (a-1) Y Z n) := by
  rw [Function.iterate_succ_apply]
  exact f.data.jets (f.data.closed _ f.data.T) f.drift n

theorem profilePair : PairTop z s z.X z.p z.T 2 (-3) 1 1 0 X Y Y T := by
  have p := (f.data.speedInf f.K).addLow f.strong (by norm_num)
  rw [sub_add_cancel] at p
  exact f.data.pair f.K f.strong p f.spin

end FastSpin

end

end QS.RankTransverse.V
