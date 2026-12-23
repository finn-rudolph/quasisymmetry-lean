module

public import QS.Lib.ClockProfileMatrix
public import QS.Lib.ClockSylvesterDet
public import QS.Lib.ClockSylvesterResultant

/-! The finite calculations for the mixed profile. The only witnesses
are polynomial coefficients, in descending order in each variable.
In particular no matrix entries, pivots or evaluation values are
supplied. All determinant checks take the same row function. The application
rewrites it once by equality to the original input rows. -/

@[expose] public section
noncomputable section
namespace QS.ClockProfile
namespace Modular

abbrev Table := List (List ℕ)

/-- Horner evaluation with an initial accumulator, for descending lists. -/
def horner (p x : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id
    (fun c _ next a => forceN ((a*x+c)%p) next) l

def value (p x : ℕ) (l : List ℕ) := horner p x l 0

def specialize (p x : ℕ) (A : Table) := A.map (value p x)

/-- A successful elimination returns (F,V) with F times the determinant
equal to V. Always check that F can be cancelled in this field. -/
def confirms (p claim : ℕ) : Option (ℕ × ℕ) → Bool
  | none => false
  | some (F,V) => !(Nat.beq (F%p) 0) && Nat.beq (V%p) (claim*F%p)

def eliminate (p m n : ℕ) (f g : List ℕ) :=
  resLoop p (3*(m+n)+3) m n f g 1 1

/-- At the final step only nonvanishing matters, so V alone suffices. -/
def coprime (p : ℕ) (P Q : List ℕ) : Bool :=
  P.all (fun c => Nat.blt c p) && Q.all (fun c => Nat.blt c p) &&
    match eliminate p (P.length-1) (Q.length-1) P Q with
    | none => false
    | some (_,V) => !(Nat.beq (V%p) 0)

def allThrough (n : ℕ) (f : ℕ → Bool) := (List.range (n+1)).all f

end Modular

/-- The three candidate minors in W over Fp[D], then the two
univariate candidates for the scaled determinants. -/
structure Candidates where
  f : Modular.Table
  h : Modular.Table
  k : Modular.Table
  P : List ℕ
  Q : List ℕ

namespace Kind
open Modular

variable (s : Kind)

/-- Read the integral coefficients via the profile's prime map. -/
def cellValue (x y : ℕ) (l : Cell s) : ℕ :=
  (l.foldr (fun t a => (s.reduce t.2.2).val * x^t.1 * y^t.2.1 + a) 0) % s.prime

def numeric (r : Fin 22 → P s) (m : Minor) (x y : ℕ) : Table :=
  List.ofFn fun i : Fin 20 => List.ofFn fun j : Fin 20 =>
    s.cellValue x y (P.cell (r (m.row i)) j)

def minorPoint (r : Fin 22 → P s) (m : Minor) (A : Table) (x y : ℕ) : Bool :=
  confirms s.prime (value s.prime y (Modular.specialize s.prime x A))
    (detLoop s.prime 20 1 1 (s.numeric r m x y))

def minorTest (r : Fin 22 → P s) (m : Minor) (A : Table) : Bool :=
  Nat.beq A.length (m.height+1) &&
    A.all (fun row => Nat.ble row.length (m.total+1)) &&
    allThrough m.total fun x => allThrough m.height (s.minorPoint r m A x)

def factorValue (x : ℕ) : ℕ :=
  (x + s.prime - (s.reduce s.aRoot).val) * (x + s.prime - (s.reduce s.bRoot).val)

/-- Interpolate the *raw* resultants. Polynomial cancellation is
justified separately, after returning from the evaluation grid. -/
def resultPoint (m n : ℕ) (A B : Table) (P : List ℕ) (x : ℕ) : Bool :=
  confirms s.prime (s.factorValue x * value s.prime x P)
    (eliminate s.prime m n (Modular.specialize s.prime x A) (Modular.specialize s.prime x B))

def resultTest (m n N : ℕ) (A B : Table) (P : List ℕ) : Bool :=
  Nat.ble P.length (N+1) && allThrough (N+2) (s.resultPoint m n A B P)

/-- Q may have any degree up to the separately proved bound. -/
def lastTest (P Q : List ℕ) : Bool :=
  Nat.beq P.length 1249 && !(Nat.beq (headN P % s.prime) 0) &&
    Nat.blt 0 Q.length && coprime s.prime P Q

def tests (r : Fin 22 → P s) (c : Candidates) : Prop :=
  s.minorTest r .f c.f = true ∧ s.minorTest r .h c.h = true ∧ s.minorTest r .k c.k = true ∧
  s.resultTest 25 25 1248 c.f c.h c.P = true ∧ s.resultTest 25 24 1186 c.f c.k c.Q = true ∧
  s.lastTest c.P c.Q = true

end Kind
end QS.ClockProfile
end
