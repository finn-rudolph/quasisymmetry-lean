module

public import QS.Defs.Space
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Boozer angles on a single flux surface and the phase of a varying field strength.
The map `X` sends lifted angles to points in space. -/

@[expose] public section

namespace QS

/-- Equality of two angles modulo `2π`, measured in radians. -/
def SameAngle (u v : ℝ) : Prop :=
  ∃ k : ℤ, u - v = (k : ℝ) * (2 * Real.pi)

/-- In the angle direction `v`, the two Boozer one-forms have constant coefficients
`b` and `c`. At each `x = X(u)` and `w = DX(u)v` these are `B · w` and
`∇s · (B × w) / ‖∇s‖²`, respectively. -/
def HasBoozerCoefficients (B : E3 → E3) (s : E3 → ℝ) (X : ℝ × ℝ → E3)
    (v : ℝ × ℝ) (b c : ℝ) : Prop :=
  ∀ u : ℝ × ℝ,
    let x := X u
    let w := fderiv ℝ X u v
    inner ℝ (B x) w = b ∧
      inner ℝ (gradient s x) (cross (B x) w) / ‖gradient s x‖ ^ 2 = c

/-- Boozer angles on `S`. The C¹ immersion `X` covers exactly `S` and identifies points
precisely modulo `2π` in both coordinates. Both one-forms have constant coefficients in
both coordinate directions. Neither coordinate has a prescribed winding. -/
structure IsJointChart (S : Set E3) (B : E3 → E3) (s : E3 → ℝ) (X : ℝ × ℝ → E3) : Prop where
  contDiff : ContDiff ℝ 1 X
  range_eq : Set.range X = S
  fibers : ∀ u v : ℝ × ℝ, X u = X v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2
  immersion : ∀ u : ℝ × ℝ, Function.Injective (fderiv ℝ X u)
  coefficients : ∃ bθ bφ cθ cφ : ℝ,
    HasBoozerCoefficients B s X (1, 0) bθ cθ ∧ HasBoozerCoefficients B s X (0, 1) bφ cφ

/-- The strength in the chart `X` is `b(Mθ - Nφ)`, where `M` and `N` are coprime integers
and `b` is nonconstant and `2π`-periodic. No regularity of `b` is assumed here. -/
def HasPrimitivePhase (B : E3 → E3) (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ) : Prop :=
  Nat.Coprime M.natAbs N.natAbs ∧ Function.Periodic b (2 * Real.pi) ∧
    (∃ u v : ℝ, b u ≠ b v) ∧
    ∀ u : ℝ × ℝ, ‖B (X u)‖ = b ((M : ℝ) * u.1 - (N : ℝ) * u.2)

/-- A primitive representation of the strength on `S`. The same map `X` supplies the
Boozer angles and realizes the nonconstant profile in the phase `Mθ - Nφ`. -/
def IsPrimitiveRepresentation (S : Set E3) (B : E3 → E3) (s : E3 → ℝ)
    (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ) : Prop :=
  IsJointChart S B s X ∧ HasPrimitivePhase B X M N b

end QS
