module

public import QS.Lib.ParticularPlaceSuper
public import QS.Lib.ParticularPlaceN
import QS.Lib.CertSum

/-! Sublinear tilt with 0 < a < 1. Scale by L⁻¹ and L/k, allowing a zero limit of Y/k. The leading
polynomial terms of M have to cancel before applying the degree-four bound. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Rows Cert Formula

noncomputable section

def sideW := weight 1 0 1
def cleanM := sumAll (rowM.map fun e => [e])
def sideChief := top jumpW sideW 5 2 cleanM
def leanM := cleanM.filter fun e => !decide (deg jumpW e.2 = 5 ∧ deg sideW e.2 = 2)

theorem side_q : good jumpW sideW 4 2 rowQ = true := by decide +kernel
theorem side_c : good jumpW sideW 5 3 rowC = true := by decide +kernel
theorem side_n : good jumpW sideW 7 4 rowN = true := by decide +kernel
theorem side_m : good jumpW sideW 5 2 cleanM = true := by decide +kernel
theorem side_l : good jumpW sideW 4 2 leanM = true := by decide +kernel
theorem side_chief : check x 39 sideChief chiefTerm = true := by decide +kernel

variable {E : Type*} [Field E]

theorem clean_eval (z : ℕ → E) : eval z cleanM = eval z rowM := by
  rw [cleanM, eval_sumAll]
  generalize rowM = p
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, sumEval_cons, ih]
    simp

theorem side_rest (z : ℕ → E) (h : chiefParam.val z = 0)
    (hm : eval z rowM = 0) : eval z leanM = 0 := by
  have he : eval z sideChief + eval z leanM = eval z cleanM :=
    split_sum z (fun e => decide (deg jumpW e.2 = 5 ∧ deg sideW e.2 = 2)) _
  have hc : eval z sideChief = 0 := by
    have hz := side_chief
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hz
    have he := val_substitute z x hz.1.1.1
    rw [← eval_poly _ hz.1.1.2, hz.2, eval_poly _ hz.1.2] at he
    simpa [val, chiefTerm, h] using he.symm
  rwa [clean_eval, hm, hc, zero_add] at he

def sideM := top jumpW sideW 4 2 leanM
def sideN := top jumpW sideW 7 4 rowN
def sideFactor := mul (c 4) (x 4)
def sideSum := sideN ++ mulP sideFactor.poly sideM

theorem side_mul : noCarry (orAll sideFactor.poly) (orAll sideM) = true := by decide +kernel

theorem side_eval (z : ℕ → E) (hn : eval z sideN = 0) (hm : eval z sideM = 0) :
    eval z sideSum = 0 := by
  rw [sideSum, eval_append, eval_mulP _ _ _ side_mul, hn, hm, mul_zero, add_zero]

end

end QS.PressurePlace.Face
