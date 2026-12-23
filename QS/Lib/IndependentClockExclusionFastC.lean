module

public import QS.Lib.IndependentClockExclusionFastForms
public import QS.Lib.ActiveClockFieldReduced
import Mathlib.Tactic.Ring

/-! Comparison at high spin. Keep the additional weight-four terms in the C row. After division by
Y³ their possible size is 4s-4-2m and every discarded term has growth strictly below m. -/

@[expose] public section

namespace QS.ClockExclusion.Weight

open ActiveClock RowLift Cert

noncomputable section

open Form in
def lowC : Form :=
  let x := v 4
  let p := v 5
  let d := v 6
  let e := v 7
  let y := v 12
  let r := v 13
  let t := v 14
  prod [num 12,sum [
    prod [num (-5),sq x,sq p,y],prod [num (-5),sq x,p,r],prod [num 5,sq x,d,y],
    prod [num (-7),x,sq p,r],prod [num (-6),x,p,d,y],prod [num (-5),x,p,t],
    prod [num 5,x,e,y],prod [num (-4),sq p,t],prod [num (-4),p,d,r],
    prod [num 4,p,e,y],prod [num (-2),p,v 15],prod [num 4,sq d,y],
    prod [num (-2),d,t],prod [num 2,e,r],prod [num 2,v 8,y]]]

def factorY := Form.times (.num (-12)) (.v 12)
def rowF := addP jet_C_0 (mulP factorY.code jet_Q2_0)

open Form in
def highF := plus (prod [num (-12),sq (v 12),sum [prod [num 10,sq (v 1),v 2,sq (v 12)],
      prod [num 5,sq (v 4),v 12],prod [num 13,v 4,v 13]]]) lowC

theorem fastC : fastCheck (-2) 0 4 rowF highF = true := by decide +kernel

theorem rowF_zero {K : Type*} [Field K] {z : ℕ → K} (h : Reduced z) :
    eval z rowF = 0 := by
  rw [rowF,eval_addP,eval_mulP _ _ _ (by decide +kernel),h.q,h.c,mul_zero,add_zero]

theorem highF_val {K : Type*} [Field K] (z : ℕ → K) :
    highF.val z = diff (z 1) (z 2) (z 4) (z 12) (z 13) + lowC.val z := by
  simp only [highF,Form.val,Form.sum,Form.prod,Form.sq,diff]
  push_cast
  ring

def lowPoly {K : Type*} [Field K] (x p d e f y r t a : K) :=
  12*(-5*x^2*p^2*y -5*x^2*p*r + 5*x^2*d*y - 7*x*p^2*r - 6*x*p*d*y -
    5*x*p*t + 5*x*e*y - 4*p^2*t - 4*p*d*r + 4*p*e*y - 2*p*a + 4*d^2*y -
    2*d*t + 2*e*r + 2*f*y)

theorem lowC_val {K : Type*} [Field K] (z : ℕ → K) :
    lowC.val z = lowPoly (z 4) (z 5) (z 6) (z 7) (z 8) (z 12) (z 13) (z 14) (z 15) := by
  simp only [lowC,Form.val,Form.sum,Form.prod,Form.sq,lowPoly]
  push_cast
  ring

end
end QS.ClockExclusion.Weight
