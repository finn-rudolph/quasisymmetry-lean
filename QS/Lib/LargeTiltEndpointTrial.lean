module

public import QS.Lib.LargeTiltEndpointReduce

/-!
Trial coefficients in half-units. Only the undivided equations on the
completed jet are used as evidence. In particular no correctness or
divisibility premise about the solver is needed.
-/

@[expose] public section

namespace QS.LargeTilt.Endpoint

open Cert ActiveClock ActiveClock.Packed Series

noncomputable section

/-- The parameter rescaling clears the jet denominators in both tests. -/
def scale : ℕ := 9699690

def variableAt (i n : ℕ) : CPoly := [(Int.ofNat (scale ^ n), 256^i)]

abbrev Trial := Axis → ℕ → CPoly

def start : Trial
  | .a, 0 => [(-1,0)]
  | .b, 0 | .s, 0 => [(-1,256^6)]
  | .y, 0 => variableAt 4 0
  | .d, 0 => variableAt 5 0
  | .h, 0 => variableAt 7 0
  | _, _ => []

def jets (p : Trial) (i : Axis) : Jet := fun n => raw (p i n)

def divide (p : CPoly) (k : ℤ) := p.map fun t => (t.1 / k, t.2)

def sc (k : ℤ) (p : CPoly) := bif intIsZero k then [] else shiftP k 0 p
def byY (k : ℤ) := shiftP k (256^4)
def byD (k : ℤ) := shiftP k (256^5)
def byJ (k : ℤ) := shiftP k (256^6)

/-- On setting the current unknowns to zero we obtain the nonlinear
forcing f. Solve in U=u, V=jv, P=−jb, S=−js, then return to the
unsigned chart for the next substitution. -/
def step (zeroA : Bool) (p : Trial) (n : ℕ) : Axis → CPoly :=
  let f := fun i => (Jet.run (jets p) (Form.rhs i) n).terms
  let k := (n : ℤ)
  let fu := reduce (f .u)
  let fv := reduce (byJ 1 (f .v))
  let plus := if n = 2 then bif zeroA then [] else sc 2 (variableAt 0 2)
    else divide (sc (-2) (addP fu fv)) (k-2)
  let minus := if n = 6 then variableAt 2 6
    else divide (sc (-2) (addP fu (negP fv))) (k-6)
  let U := divide (addP plus minus) 2
  let V := divide (addP plus (negP minus)) 2
  let w := if n = 6 then variableAt 3 6 else divide (sc (-2) (f .w)) (k-6)
  let ra := addP (negP (reduce (f .a)))
    (addP (sc 12 U) (byY 1 (addP (sc (-8) U) (sc 2 V))))
  let ry := addP (sc (-2) (f .y)) (byY (-4) U)
  let det := 4*(k+3)*(k+4)
  let a := divide (reduce (addP (sc k ra) (byD 1 ry))) det
  let y := divide (addP (byY 4 ra) (sc (4*(k+7)) ry)) det
  let rs := sumAll [byJ 1 (f .s), sc 112 U, byY (-64) U, sc (-32) V, byY 16 V,
    sc (-320) a, byD 8 y]
  let P := if n = 3 then sc (-2) (variableAt 1 3) else divide (reduce rs) (-8*k*(k-3))
  let S := divide (sc (2-k) P) 2
  fun i => match i with
    | .u => U
    | .v => byJ (-1) V
    | .a => a
    | .y => y
    | .b => byJ 1 P
    | .s => byJ 1 S
    | .w => w
    | _ => []

def trial (zeroA : Bool) : ℕ → Trial
  | 0 => start
  | n+1 => fun i j =>
    bif Nat.beq j (n+1) then step zeroA (trial zeroA n) (n+1) i else trial zeroA n i j

def testFlow (p : Trial) (n : ℕ) (i : Axis) : Bool :=
  check (times (Jet.num (mass i * n) 0) (raw (p i n)))
    (times (const (-2)) (normal (Jet.run (jets p) (Form.rhs i) n)))

def axes : List Axis := [.u,.v,.a,.b,.s,.y,.w,.d,.h]

def through (p : Trial) (N : ℕ) : Bool :=
  (List.range (N+1)).all fun n => axes.all (testFlow p n)

/-- Use the linear combinations at the four slots, since at index six
the individual u and v coefficients can include lower-order products. -/
def anchors (p : Trial) (zeroA : Bool) : Bool :=
  check (normal (plus (raw (p .u 2)) (times (v 6) (raw (p .v 2)))))
    (raw (bif zeroA then [] else sc 2 (variableAt 0 2))) &&
  check (normal (times (neg (v 6)) (raw (p .s 3)))) (raw (variableAt 1 3)) &&
  check (normal (plus (raw (p .u 6)) (neg (times (v 6) (raw (p .v 6))))))
    (raw (variableAt 2 6)) &&
  check (raw (p .w 6)) (raw (variableAt 3 6))

def checked (p : Trial) (zeroA : Bool) (N : ℕ) :=
  anchors p zeroA && through p N

def row (p : Trial) (n : ℕ) := normal (Jet.run (jets p) Form.residual n)

end
end QS.LargeTilt.Endpoint
