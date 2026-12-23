module

public import QS.Lib.LargeTiltSeriesJet

/-!
Trial coefficients for the flow in half-units. The divisions below only
construct a candidate. The check substitutes that candidate back in the
undivided equations, including at the resonances.
-/

@[expose] public section

namespace QS.LargeTilt.Series

open Cert ActiveClock
open ActiveClock.Packed

noncomputable section

/-- Product of the primes up to 19. -/
def scale : ℕ := 9699690

def seed (i n : ℕ) : CPoly := [(Int.ofNat (scale ^ n), 256^i)]

def initial : Axis → ℕ → CPoly
  | .d, 0 => seed 6 0
  | .h, 0 => seed 7 0
  | _, _ => []

def jets (p : Axis → ℕ → CPoly) (i : Axis) : Jet := fun n => raw (p i n)

def divide (p : CPoly) (d : ℤ) : CPoly :=
  p.map fun t => (t.1 / d, t.2)

/-- With slot n still zero, only the nonlinear forcing remains. The
angular determinant is proportional to (n−4)(n−7). -/
def step (p : Axis → ℕ → CPoly) (n : ℕ) : Axis → CPoly :=
  let f := fun i => (Jet.run (jets p) (Form.rhs i) n).terms
  let k := (n : ℤ)
  let u := if n = 2 then seed 0 2 else divide (shiftP (-2) 0 (f .u)) (k-2)
  let v := if n = 2 then seed 1 2 else divide (shiftP (-2) 0 (f .v)) (k-2)
  let y := if n = 4 then seed 4 4 else divide (shiftP (-2) 0 (f .y)) (k-4)
  let w := if n = 10 then seed 5 10 else divide (shiftP (-2) 0 (f .w)) (k-10)
  let a := if n = 1 then [] else
    divide (addP (addP (f .a) (shiftP 4 0 u)) (shiftP (-1) (256^6) y)) (-4*(k-1))
  let b := if n = 4 then seed 2 4 else if n = 7 then seed 3 7 else
    divide (addP (f .s) (shiftP (-80) 0 v)) (8*(k-4)*(k-7))
  let s := if n = 2 then [] else divide (shiftP (2-k) 0 b) 2
  fun i => match i with
    | .u => u
    | .v => v
    | .a => a
    | .b => b
    | .s => s
    | .y => y
    | .w => w
    | _ => []

def trial : ℕ → Axis → ℕ → CPoly
  | 0 => initial
  | n+1 => fun i j =>
    bif Nat.beq j (n+1) then step (trial n) (n+1) i else trial n i j

def testFlow (p : Axis → ℕ → CPoly) (n : ℕ) (i : Axis) : Bool :=
  check (times (Jet.num (mass i * n) 0) (raw (p i n)))
    (times (const (-2)) (Jet.run (jets p) (Form.rhs i) n))

def axes : List Axis := [.u,.v,.a,.b,.s,.y,.w,.d,.h]

def testThrough (p : Axis → ℕ → CPoly) (N : ℕ) : Bool :=
  (List.range (N+1)).all fun n => axes.all (testFlow p n)

end
end QS.LargeTilt.Series
