module

public import QS.Lib.ClockOrdinaryPoleDivergentCode
public import QS.Lib.ClockOrdinaryPoleProjection


/-! Six ordinary orders in q = 1/k. Slots 2,3 hold n and 1/n. Slots 4 to 7 hold Δ, W, 1/n⁴ and b(0)/n³. The two leading residues are 39 and 40. The triples for tilt, speed and spin start at 41. The oscillators start at 59. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Divergent

open Form
open Slice.Lift (asPacked)
open Eliminate

def index (i j : ℕ) := 41+3*(j-1)+i
def modeIndex (i j : ℕ) := if j = 0 then i else 59+6*(j-1)+(i-19)
def jet (i : ℕ) : Seq := fun j =>
  if j = 0 then v (if i = 2 then 40 else 39) else v (index i j)

def oscillator (i : ℕ) : Seq := fun j => v (modeIndex i j)
def tail (i : ℕ) : Seq := if i < 25 then oscillator i else Seq.cn (v i)

def whole : State := ⟨num 1,jet 0,jet 1,jet 2,tail⟩

def ric : Seq :=
  let x := jet 0
  let k := Seq.cn (sq (v 2))
  Seq.add (Seq.mul (jet 1) (Seq.add x (Seq.diff (num 1) x)))
    (Seq.mul (Seq.cn (num (-1))) (Seq.add (Seq.mul x x)
      (Seq.add (Seq.shift true 2 k)
        (Seq.add (Seq.shift true 6 (Seq.cn (times (num (-1)) (sq (v 2)))))
          (Seq.shift true 3 (Seq.mul (Seq.cn (times (num 2) (v 2))) (jet 2)))))))

def osc (i k : ℕ) (m : ℤ) : Seq :=
  Seq.add (Seq.mul (jet 1) (Seq.diff (num 1) (oscillator i)))
    (Seq.shift true 1 (Seq.mul (Seq.cn (times (num m) (v 2))) (oscillator k)))

/-- A constant coefficient scales just the requested order of its monomial. -/
def contribution (d j : ℕ) (a : ℤ × ℕ) : Packed :=
  let k := ((d:ℤ) - height (weight a.2 39)).toNat
  asPacked (Seq.shift true k (fun i => times (num a.1) (mon whole.slot a.2 39 i)) j)

/-- Sum by balanced merges. Adding the result to itself drops zero
coefficients before the successive variable eliminations. -/
def packedRow (d : ℕ) (p : CPoly) (j : ℕ) : Packed :=
  let t := Packed.collect (p.map (contribution d j))
  t.plus t

def Q (j : ℕ) := packedRow 4 jet_Q2_0 j
def C (j : ℕ) := packedRow 5 jet_C_0 j
def M (j : ℕ) := packedRow 4 Code.lowM j
def N (j : ℕ) := packedRow 7 jet_N_0 j

def guards := jet_Q2_0.all (guard 4) && jet_C_0.all (guard 5) &&
  Code.lowM.all (guard 4) && jet_N_0.all (guard 7)

def basic : List Packed.Rule := [Integral.ni,r₂,u₂ 40]
def profiles : List Packed.Rule := [pp₀,
  ⟨1,[27],asPacked (Form.plus (v 25) (v 4))⟩,
  ⟨1,[35],asPacked (times (v 5) (v 3))⟩,
  ⟨16,[29],asPacked (times (Form.plus (num 169) (times (num (-48)) (v 4))) (v 26))⟩,
  ⟨108,[28],asPacked (sum [times (num 108) (v 30),times (num 116) (sq (v 4)),
    times (num 68) (v 4),num 23,times (num (-116)) (sq (v 26))])⟩]

def finalRules : List Packed.Rule := [
  ⟨1,[20],asPacked (times (v 7) (cube (v 2)))⟩,
  Integral.ni,⟨1,[3,3,3,3],Packed.v 6⟩]

structure Inputs (z : ℕ → ℂ) : Prop where
  reality : Reality z
  base : Valid z basic
  initial : Valid z profiles
  last : Valid z finalRules
  riccati : ∀ j ≤ 6, Root z (asPacked (ric j))
  q : ∀ j ≤ 6, Root z (Q j)
  c : ∀ j ≤ 6, Root z (C j)
  m : ∀ j ≤ 6, Root z (M j)
  n : ∀ j ≤ 3, Root z (N j)
  a₁ : ∀ j ≤ 6, Root z (asPacked (osc 19 20 1 j))
  b₁ : ∀ j ≤ 6, Root z (asPacked (osc 20 19 (-1) j))
  a₂ : ∀ j ≤ 6, Root z (asPacked (osc 21 22 2 j))
  b₂ : ∀ j ≤ 6, Root z (asPacked (osc 22 21 (-2) j))

end Series.Divergent

end

end QS.ClockCurve.Curve.OrdinaryPole
