module

public import QS.Data.ClockQuadraticExample
public import QS.Lib.QuarticExampleChart

/-! The six P5 tests of the matched quadratic conic. Specialize the
strength parity, zero shear and zero first pressure jet at the source.
Keep k, k⁻¹, n, n⁻¹, A, z = -Dk/n and the profile values as indeterminates
until after reconstruction. In this example the free I₆ slot holds V.
The forcing is (-V k z, V(k² - A)), including at a turn. -/

@[expose] public section

namespace QS.ClockQuadraticExample

open Cert PressureInput PressureQuartic Quartic.Tables Quartic.Ellipse
open QuarticExample (Scaled)

noncomputable section

def sources : QIns :=
  { profiles with
    P := { profiles.P with
      b := fun i j => if j % 2 = 0 then atom (20 + 6*i + j) else []
      j₂ := [], j₄ := [], jn := [], pp := []
      a := fun j => if j = 2 then [(-1, 256^0 + 256^6 + 256^7)] else []
      bm := fun j => if j = 2 then [(1, 256^0 + 256^0 + 256^7), (-1, 256^5 + 256^7)] else [] }
    c4 := [(-1, 256^17)] }

def inputs : Ins where
  rs := rates
  cs := consts
  k := cO (atom 0)
  ki := cO (atom 1)
  k2i := cstO 2 (atom 1)
  nk := [(1, 256^1 + 256^3)]
  τ := tau 1
  σ := cO sig
  density := density4O 4 sources
  longitudinal := longitudinal4O 4 sources
  radial := radial4O sources
  angular := angularO 3 sources.P
  speed := speedO 4 sources.P

/-- Reconstruct each displacement, including the free column, through
exactly its own degree. -/
def second := advO 2 inputs 2 (leadingO inputs)
def third := advO 3 inputs 3 second
def fourth := advO 4 inputs 4 third

/-- The conic relation z² = 2A - k² - k⁻². -/
def energy : CPoly := [(-1, 256^0 + 256^0), (-1, 256^1 + 256^1), (2, 256^5)]

/-- On a failed guard the term stays unchanged. -/
def lowerTerm (c : ℤ) (m : ℕ) : CPoly :=
  let r := m - (256^6 + 256^6)
  if r + 256^6 + 256^6 = m ∧ digit r 6 < 254 ∧ noCarry r (orAll energy) = true then
    shiftP c r energy
  else [(c, m)]

def lower (p : CPoly) := sumAll (p.map fun t => lowerTerm t.1 t.2)

def simplify : ℕ → CPoly → CPoly
  | 0, p => redP p
  | j+1, p => simplify j (redP (lower p))

def strengthAt : ℕ → ℕ → Scaled
  | 0, 2 => Input.b02
  | 2, 0 => Input.b20
  | 1, 2 => Input.c12
  | 3, 0 => Input.c30
  | 4, 0 => Input.e40
  | 2, 2 => Input.e22
  | 0, 4 => Input.e04
  | _, _ => ⟨1, []⟩

/-- Assign slot 0 to t = n, moving k to slot 10. -/
def assign (i : ℕ) : Scaled :=
  if i < 20 then
    match i with
    | 0 => ⟨1, atom 10⟩
    | 2 => Input.freq
    | 3 => Input.invn
    | 5 => Input.amp
    | 7 => Input.V
    | 10 => ⟨1, []⟩
    | 12 => Input.current
    | 13 => Input.I4
    | 17 => Input.pp2
    | _ => ⟨1, atom i⟩
  else strengthAt ((i-20)/6) ((i-20)%6)

def zeroRow (p : CPoly) : Bool := Scaled.check assign Input.constant Input.tail p

def columns (m : ℕ) : OTab → Bool
  | none => false
  | some (N, T) => !(Nat.beq N 0) && (List.range m).all fun i =>
      zeroRow (simplify 5 (lookT T (m-1-i) i))

def check : Bool :=
  columns 2 (terminalO 2 inputs second 2) &&
  columns 3 (terminalO 3 inputs third 3) &&
  columns 4 (terminalO 4 inputs fourth 4)

end
end QS.ClockQuadraticExample
