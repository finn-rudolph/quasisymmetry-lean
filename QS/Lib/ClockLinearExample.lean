module

public import QS.Lib.ClockQuadraticExample

/-! The examples for `IndependentClockDimension` and `IndependentClockExclusion`. Evaluate the *same*
shape recursion with the first oscillator and the index-one cubic. Only
after differentiation replace the constants by their values. The one
algebraic parameter is the positive frequency t = n. -/

@[expose] public section

namespace QS.ClockLinearExample

open Cert PressureInput PressureQuartic Quartic.Tables Quartic.Ellipse
open QuarticExample (Scaled)
open ClockQuadraticExample (simplify)

noncomputable section

/-! Profiles for the two examples in terms of r = A². -/

def radiusSq (lifted : Bool) : ℚ := if lifted then 5308912/2419885 else 112/85

def strength (r : ℚ) : ℕ → ℕ → ℚ
  | 2, 0 => (7143267*r^2 + 920248*r + 175616) / (26244*r*(219*r + 28))
  | 0, 2 => (10781445*r^2 + 4118632*r + 175616) / (26244*r*(219*r + 28))
  | 3, 0 => (1528031445239*r^3 - 27214160764*r^2 + 18435678464*r + 99574272) /
      (17006112*r*(219*r + 28)^2)
  | 1, 2 => (447387672251*r^3 - 400512654220*r^2 - 11627115136*r + 99574272) /
      (17006112*r*(219*r + 28)^2)
  | _, _ => 0

def slope (r : ℚ) := 28*(85*r - 112)/(6561*r)

def current (r : ℚ) :=
  (100601079449*r^3 + 153553778*r^2 + 8909378744*r - 127135008) /
    (708588*r*(219*r + 28)^2)

def linear (r : ℚ) := (117181*r - 136864)/(53217*r + 6804)

/-- The cubic multiplier divided by n, using A n² = 56/243. -/
def cubic (lifted : Bool) : ℚ :=
  if lifted then -(58676507714214142240/580772104607475459)*(56/243) else 0

/-- A = alpha r * t², t⁴ = fourthPower r. -/
def alpha (r : ℚ) := 243*r/56
def fourthPower (r : ℚ) := (56/243)^2/r

/-! The signed conic frequency w is -t/2. Slot 2 is w, slot 4 is
1/(2w), and slots 7 and 8 store the two independent amplitudes.
Thus σ = -z/k, τ = -w/k², -Kσ = kz. -/

def cosine (i : ℕ) : CPoly :=
  [(1, 256^0 + 256^0 + 256^i), (-1, 256^5 + 256^i)]

def sine (i : ℕ) : CPoly := [(1, 256^0 + 256^6 + 256^i)]

def sources : QIns :=
  { profiles with
    P := { profiles.P with
      b := fun i j => if i+j ≤ 3 ∧ j % 2 = 0 then atom (20 + 6*i + j) else []
      n := [(-2, 256^2)], ni := [(-1, 256^4)]
      j₂ := [], j₄ := [], jn := [], pp2 := []
      a := fun j => if j = 1 then sine 7 else []
      bm := fun j => if j = 1 then cosine 7 else [] }
    c4 := [], a31 := sine 8, b31 := cosine 8 }

def inputs : Ins where
  rs := rates
  cs := consts
  k := cO (atom 0)
  ki := cO (atom 1)
  k2i := cstO 2 (atom 1)
  nk := [(-1, 256^1 + 256^4)]
  τ := cO [(-1, 256^1 + 256^1 + 256^2)]
  σ := cO sig
  density := density4O 4 sources
  longitudinal := longitudinal4O 4 sources
  radial := radial4O sources
  angular := angularO 3 sources.P
  speed := speedO 4 sources.P

def second := advO 2 inputs 2 (leadingO inputs)
def third := advO 3 inputs 3 second
def fourth := advO 4 inputs 4 third

/-- A rational multiple of t^e in the specialization ring. -/
def term (q : ℚ) (e : ℕ) : Scaled := ⟨q.den, [(q.num, e)]⟩

/-- Specialize at k = 2t only for the two nonvanishing tests. Otherwise
move k to slot 10 and retain both k and k⁻¹ as indeterminates. -/
def assign (lifted sample : Bool) (i : ℕ) : Scaled :=
  let r := radiusSq lifted
  if i < 20 then
    match i with
    | 0 => if sample then term 2 1 else ⟨1, atom 10⟩
    | 1 => if sample then term (1/(2*fourthPower r)) 3 else ⟨1, atom 1⟩
    | 2 => term (-1/2) 1
    | 4 => term (-1/fourthPower r) 3
    | 5 => term (alpha r) 2
    | 7 => term (linear r) 1
    | 8 => term (cubic lifted) 1
    | 10 => term 0 0
    | 12 => term (3/2*alpha r) 3
    | 13 => term (current r * alpha r) 3
    | 16 => term (slope r) 0
    | _ => ⟨1, atom i⟩
  else term (strength r ((i-20)/6) ((i-20)%6)) 0

def zeroTest (lifted : Bool) (p : CPoly) : Bool :=
  let q := fourthPower (radiusSq lifted)
  Scaled.check (assign lifted false) (-q.num) [(q.den, 4)] (simplify 5 p)

/-- At k = 2t both remaining columns are t³ times rational numbers.
Check that all exponents lie in that congruence class, then evaluate
the rational factors exactly. -/
def factor (q : ℚ) : CPoly → ℚ
  | [] => 0
  | (a,e) :: p => (a : ℚ) * q^(e/4) + factor q p

def nonzeroTest (p : CPoly) : Bool :=
  let s := Scaled.subst (assign true true) (simplify 5 p)
  s.num.all (fun a => decide (a.2 < 256 ∧ a.2 % 4 = 3)) &&
    decide (factor (fourthPower (radiusSq true)) s.num ≠ 0)

def column (m i : ℕ) (test : CPoly → Bool) : OTab → Bool
  | none => false
  | some (N,T) => !(Nat.beq N 0) && test (lookT T (m-1-i) i)

def lower (lifted : Bool) : Bool :=
  column 2 0 (zeroTest lifted) (terminalO 2 inputs second 2) &&
  column 3 2 (zeroTest lifted) (terminalO 3 inputs third 3) &&
  column 3 0 (zeroTest lifted) (terminalO 3 inputs third 3)

def upper : Bool :=
  let T := terminalO 4 inputs fourth 4
  column 4 3 (zeroTest true) T && column 4 2 nonzeroTest T && column 4 0 nonzeroTest T

end
end QS.ClockLinearExample
