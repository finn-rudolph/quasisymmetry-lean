module

public import QS.Proofs.TransverseEndDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Free jets after keeping K+4W² and DW−W² as independent variables. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

structure FastData (z : Jet F) (s : Scale o z.K E) (J : F) (X Y T : E)
    (a : ℚ) (A B : E) : Prop extends FastPoint z s J X Y T where
  first : s.Top z.defA a A
  second : s.Top z.defB a B

namespace FastData

variable (f : FastData z s J X Y T a A B)
include f

theorem jetsA (n : ℕ) : s.Top (z.D^[n] z.defA) (a+n*1) (nominal 1 a Y A n) :=
  f.data.jets f.memA f.first n

theorem jetsX (n : ℕ) : s.Top (z.D^[n] (z.D z.X)) (0+n*1) (nominal 1 0 Y (X^2) n) :=
  f.data.jets (f.data.closed _ f.data.X) f.derivative n

end FastData

end

end QS.RankTransverse.V
