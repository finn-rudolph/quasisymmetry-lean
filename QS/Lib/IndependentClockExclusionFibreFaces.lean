module

public import QS.Lib.IndependentClockExclusionFibreRows
import Mathlib.Tactic.Ring

/-! First fibre of Q and C. Subtract 12 times the spin times the
integer Q row from the integer C row. The displayed formulas are
checked on the existing jet polynomials. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre.Forms

open ActiveClock MomentField Edge PressurePlace PressurePlace.Face Formula RowLift Cert

noncomputable section

def model (i : ℕ) := if i = 0 then Formula.c 1 else Formula.x i

def common := sum [
    prod [sqN,sum [mul (.c 2) (Formula.x 25),mul (.c (-4)) (Formula.x 27),mul (.c (-1)) (Formula.x 37),.c (-1)]],
    prod [.c 6,Formula.x 2,Formula.x 26,Formula.x 4],
    prod [sqX,sum [.c 2,mul (.c (-4)) (Formula.x 25),mul (.c 2) (Formula.x 27),mul (.c (-1)) (Formula.x 37)]]]

def qF := sum [common,prod [.c (-6),Formula.x 4,Formula.x 5],mul (.c 2) (Formula.x 6),
  prod [.c (-4),Formula.x 4,Formula.x 5,y2],prod [.c (-4),Formula.x 4,Formula.x 12,Formula.x 13],
  prod [.c (-16),Formula.x 5,Formula.x 12,Formula.x 13],prod [.c 8,Formula.x 12,Formula.x 14],
  mul (.c 8) (power (Formula.x 13) 2),prod [.c 2,sqN,y2]]

def diffF := sum [
  prod [.c 6,Formula.x 12,sum [common,prod [.c (-10),Formula.x 4,Formula.x 5],mul (.c 8) p2,mul (.c 4) (Formula.x 6)]],
  prod [.c (-6),Formula.x 4,Formula.x 13],prod [.c 12,Formula.x 5,Formula.x 13],mul (.c (-6)) (Formula.x 14),
  prod [.c (-12),y2,sum [prod [.c 5,sqX,Formula.x 12],prod [.c 13,Formula.x 4,Formula.x 13],mul sqN (Formula.x 12)]]]

def cF := add (prod [.c 12,Formula.x 12,qF]) diffF

theorem qOk : check model 39 (face 2 jet_Q2_0) qF = true := by decide +kernel
theorem cOk : check model 39 (face 3 jet_C_0) cF = true := by decide +kernel

variable {u : Site} (f : Fibre u)

theorem check_fibre {p : CPoly} {F : Formula} (h : check model 39 p F = true)
    (he : eval f.coord p = 0) : F.val f.coord = 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hz : (fun i => (model i).val f.coord) = f.coord := by
    ext i
    unfold model
    split
    · subst i; rw [f.coord_zero,Formula.val,Int.cast_one]
    rfl
  rw [← Formula.eval_poly _ h.1.2,← h.2,Formula.eval_poly _ h.1.1.2,
    val_substitute _ _ h.1.1.1,hz,he]

theorem q_zero : qF.val f.coord = 0 := check_fibre f qOk f.q

theorem c_zero : diffF.val f.coord = 0 := by
  have he := check_fibre f cOk f.curl
  rw [cF,Formula.val] at he
  simpa only [prod,Formula.val,q_zero,mul_zero,zero_add] using he

end
end QS.ClockExclusion.Site.Fibre.Forms
