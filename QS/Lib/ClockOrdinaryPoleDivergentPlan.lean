module

public import QS.Lib.ClockOrdinaryPoleDivergentJets


/-! Elimination order for the ordinary divergent pole. All coefficients are taken from the four existing rows. The last two univariate relations are computed in the kernel. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Divergent

open Eliminate
open Slice.Lift (asPacked)

abbrev Steps := List Packed.Rule
def r := Packed.v 39
def s := Packed.v 40
def n := Packed.v 2
def invN := Packed.v 3

def reduce (rs : Steps) (p : Packed) := clean (applyRules (applyRules p rs) basic)

def push (rs : Steps) (i : ℕ) (p : Packed) :=
  rs ++ [solve [i] (reduce rs p)]

/-- At each positive order solve for V, X, U, in that order.
The four oscillator equations have constant pivots after multiplying
by the leading speed. -/
def nextOrder (rs : Steps) (j : ℕ) : Steps :=
  let t := push rs (index 1 j) (r.times (asPacked (ric j)))
  let t := push t (index 0 j) (r.times (Q j))
  let t := push t (index 2 j) (C j)
  let t := push t (modeIndex 19 j) (r.times (asPacked (osc 19 20 1 j)))
  let t := push t (modeIndex 20 j) (r.times (asPacked (osc 20 19 (-1) j)))
  let t := push t (modeIndex 21 j) (r.times (asPacked (osc 21 22 2 j)))
  push t (modeIndex 22 j) (r.times (asPacked (osc 22 21 (-2) j)))

def first := nextOrder (push profiles 19 ((Packed.prod [r,s,n]).times (M 0))) 1

/-- After clearing the common tilt correction, the real part is a
constant times n B. The other relation determines c₁₂ in terms of b₂₀. -/
def combo := reduce first ((N 1).plus (((Packed.const 8).times r).times (M 1)))

def start : Steps :=
  let t := push first 26 (invN.times (project false combo))
  let t := push t 30 ((s.times n).times (project true combo))
  let t := push t 25 ((s.times n).times (M 1))
  let t := push (nextOrder t 2) 36 (n.times (M 2))
  push (nextOrder t 3) 21 (r.times (M 3))

def allSteps := nextOrder (nextOrder (nextOrder start 4) 5) 6

/-- Express W²/n⁴ through Δ by r N₂. The multiplier r clears the odd power r⁵ in the q chart. N₃ is taken in the imaginary
component once M₃ has removed the second cosine. -/
def n₂ := clean (applyRules (reduce start ((r.times invN.sq).times (N 2))) finalRules)
def n₃ := clean (applyRules ((s.times invN).times (project true (reduce start (N 3))))
  (basic ++ finalRules))
def removeH (p : Packed) := clean (applyRule (solve [5,5,6] n₂) p 5)
def wRelation := removeH n₃

def m₄ := clean (applyRules (reduce allSteps (invN.sq.sq.times (M 4))) finalRules)
def m₅ := clean (applyRules (reduce allSteps
  ((Packed.prod [s,invN,invN.sq]).times (M 5))) finalRules)
def m₆ := clean (applyRules (reduce allSteps
  ((invN.sq.times invN.sq.sq).times (M 6))) finalRules)

/-- Eliminate b(0)/n³, then W²/n⁴ and W. At order six multiply
by W² to clear the last bare factor of 1/n⁴. No division by W. -/
def degreeEight := Eliminate.cross [5] wRelation (removeH (Eliminate.cross [7] m₄ m₅))
def degreeEleven := reduceDegree [5] wRelation
  (removeH ((Packed.v 5).sq.times (Eliminate.cross [7] m₄ m₆))) 2
def last := descend 4 (reduceDegree (List.replicate 8 4) degreeEight degreeEleven 4)
  degreeEight 7
def checkAll := guards && absurdity last

end Series.Divergent

end

end QS.ClockCurve.Curve.OrdinaryPole
