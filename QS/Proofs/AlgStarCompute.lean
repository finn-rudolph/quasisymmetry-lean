module

public import QS.Proofs.AlgStarField
public import QS.Lib.AlgStarJet

/-! The finite recurrence at the star. Compute a candidate jet in Lean,
then substitute it back into every differential equation. Correctness
does not rely on any divisibility or pivot choices made by the solver.
The residual entries use the integer scales in AlgStarInputs. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Compute

open Cert PressurePlace SeriesJet

noncomputable section

/-- Clear all slot denominators by scaling the rate-one parameter. -/
def γ : ℕ := 420

def variableAt (i n : ℕ) : CPoly := [(Int.ofNat (Nat.pow γ n), Nat.pow 256 i)]

def start : ℕ → Jet
  | 0 => const 0
  | 1 => const 1
  | 2 => const 0
  | 3 => const 2
  | 4 => const (-4)
  | 5 => const 0
  | 6 => fun n => Value.raw (bif Nat.beq n 0 then variableAt 5 0 else [])
  | _ => fun n => Value.raw (bif Nat.beq n 0 then variableAt 6 0 else [])

def times (z : ℤ) := shiftP z 0

def divide (k : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) [] (fun t _ r =>
    (Int.ediv t.1 (Int.ofNat k),t.2) :: r) p

/-- The order-two resonance of b determined by the pressure row. -/
def pivot : CPoly :=
  let X := variableAt 0 2
  let Y := variableAt 1 2
  let B := variableAt 2 2
  let V := variableAt 3 4
  let A := variableAt 4 4
  let P := addP (times (-3) X) (addP (times 4 Y) (times 3 B))
  let Q := addP (times (-3) Y) (times (-1) B)
  addP (divide 8 (addP (mulP X P) (mulP Y Q))) (addP (times 4 V) (times (-5) A))

/-- Solve the linear part with the current coefficient initially zero.
The divisors after the first two even slots are n−2 and n−4. -/
def solve (old : ℕ → Jet) (n i : ℕ) : CPoly :=
  let src := fun j => (SeriesJet.subst old (velocity j) n).poly
  let two := Nat.beq n 2
  let four := Nat.beq n 4
  let slow := fun p => divide (Nat.mul 32 (Nat.sub n 2)) p
  let fast := fun p => divide (Nat.mul 32 (Nat.sub n 4)) p
  let X := bif two then variableAt 0 2 else slow (src 0)
  let Y := bif two then variableAt 1 2 else slow (src 5)
  let T := bif four then variableAt 3 4 else bif two then [] else fast (src 1)
  let A := bif four then variableAt 4 4 else bif two then divide 4 (negP (addP X Y))
    else fast (addP (src 2) (times 16 (addP X Y)))
  let S := bif two then variableAt 2 2 else
    slow (addP (src 4) (times 32 (addP (addP X Y) (addP (times 4 A) (times (-8) T)))))
  let B := bif four then pivot else bif two then addP A (divide 2 (negP S))
    else fast (addP (src 3) (times 32 (addP S (addP (times 4 T) (times (-2) A)))))
  args X T A B S Y [] [] i

def extend (old : ℕ → Jet) (n : ℕ) : ℕ → Jet := fun i m =>
  bif Nat.beq m n then Value.raw (solve old n i) else old i m

def expand : ℕ → ℕ → Jet :=
  Nat.rec start fun k old => extend old (Nat.mul 2 (Nat.succ k))

def state := expand 11

def all (p : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun i r => r && p i)

def fields (n : ℕ) : Bool :=
  all (fun i => (SeriesJet.subst state (velocity i) n).equal
    (scale 32 (SeriesJet.euler (state i)) n)) 6

def residual (offset z n : ℕ) : Value :=
  let i := Nat.add offset (Nat.div n 2)
  let k := Nat.div (Nat.mul z (Nat.pow γ n)) (denominator i)
  Value.raw (bif Nat.beq (Nat.mod n 2) 0 then times (Int.ofNat k) (residualRow i) else [])

def modelM := SeriesJet.subst state rForm
def modelN := SeriesJet.subst state nForm

/-- The unknown logarithmic solution is R minus the residual vector. -/
def modelW := SeriesJet.add modelM (SeriesJet.neg (residual 0 16))

def pressure (n : ℕ) : Bool :=
  (SeriesJet.euler modelW n).equal (SeriesJet.mul (SeriesJet.subst state mRate) modelW n)

def transport (n : ℕ) : Bool :=
  (SeriesJet.euler modelN n).equal
    (SeriesJet.add (SeriesJet.mul (SeriesJet.subst state nRate) modelN) (residual 12 480) n)

def pole : Bool :=
  (scale (Int.ofNat wDenominator) modelM 12).equal
    (Value.raw (times (Int.ofNat (Nat.mul 12 (Nat.pow γ 12))) wRow))

def check (N : ℕ) := all (fun n => fields n && pressure n && transport n) N

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Compute
