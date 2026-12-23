module

public import QS.Proofs.TransverseEndSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Change coordinates at the zero of the leading speed. S is the shifted tilt. V measures its Riccati defect. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}

def Jet.slowS (z : Jet F) (I : F) := z.X-I*z.r
def Jet.slowL (z : Jet F) := z.p-z.X
def Jet.slowV (z : Jet F) (I : F) := 2*I*z.r*(z.minus I)

theorem Flow.slowX (_h : Flow z) (I : F) : z.X = z.slowS I+I*z.r := by
  rw [Jet.slowS,sub_add_cancel]

theorem Flow.slowp (_h : Flow z) (I : F) : z.p = z.slowS I+I*z.r+z.slowL := by
  rw [Jet.slowS,Jet.slowL];ring

theorem Flow.slowq (h : Flow z) (i : I^2 = -1) :
    z.minus I = -I*z.K*z.slowV I/2 := by
  rw [Jet.slowV]
  linear_combination I^2*(z.minus I)*h.unit + (z.minus I)*i

theorem Flow.dSlowS (h : Flow z) (i : I^2 = -1) :
    z.D (z.slowS I) = (z.slowS I)^2+z.slowV I := h.shifted i

theorem Flow.dSlowK (h : Flow z) : z.D z.K = 2*z.K*z.slowL := h.dK
theorem Flow.dSlowr (h : Flow z) : z.D z.r = -(2*z.r*z.slowL) := h.dr

end

end QS.RankTransverse.V
