module

public import QS.Defs.FamilyTranslation
public import QS.Defs.RotationJets

/-! Continuation at an isodynamic torus, split according to the pairing.
See `statements/IsodynamicZeroPairingJoin.md` for the common setting and
`statements/IsodynamicNonzeroPairingJoin.md` for the family of charts. -/

@[expose] public section

namespace QS

/-- Only the joining leaf has constant strength. Its chart need not exhibit a phase. -/
structure HasIsodynamicJoin (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ)
    (t₀ : ℝ) : Prop where
  angular : ∀ t ∈ I, t ≠ t₀ → ∃ (Y : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
    IsPrimitiveRepresentation (leaf V s t) B s Y M N b
  chart : ∃ Y : ℝ × ℝ → E3, IsJointChart (leaf V s t₀) B s Y
  constant : HasConstantStrength (leaf V s t₀) B

/-- Data of a band, action, rotation and designated label. -/
structure IsoJoin where
  V : Set E3
  B : E3 → E3
  p : E3 → ℝ
  s : E3 → ℝ
  I : Set ℝ
  Φ : ℝ → E3 → E3
  K : E3 → E3
  Ψ : E3 → ℝ
  A : ℝ → ℝ
  a : ℝ → ℝ
  o : E3
  e : E3
  t₀ : ℝ

namespace IsoJoin

variable (d : IsoJoin)

def S := leaf d.V d.s d.t₀

/-- Data through flatness. The coefficient tests use just this much
of the band and action, with their own chart and order assumptions. -/
structure Core : Prop where
  band : IsRegularBand d.V d.B d.p d.s d.I
  action : IsRegularAngularAction d.V d.B d.s d.I d.Φ d.K d.Ψ d.A d.a
  unit : ‖d.e‖ = 1
  mem : d.t₀ ∈ d.I
  flat : MatchesRotationToAllOrders d.S d.K d.o d.e

/-- Common conditions for an isodynamic join before the split by pairing. -/
structure Valid : Prop extends d.Core where
  leaves : HasIsodynamicJoin d.V d.B d.s d.I d.t₀

/-- Agreement with rotation on a two-sided collar inside the prescribed interval. -/
def Collar (D : Set ℝ) : Prop :=
  ∃ E : Set ℝ, IsBandInterval D E ∧ d.t₀ ∈ E ∧ MatchesRotationOn d.V d.s E d.K d.o d.e

/-- Common features of the two circular vacuum witnesses, m = 0 or 1. -/
structure Vacuum (m : ℝ) : Prop where
  valid : d.Valid
  label : d.t₀ = 0
  pressure : d.p = fun _ => 0
  pairing : d.A = fun _ => m
  speed : d.a = fun _ => 1
  primitive : d.Ψ = d.s
  rotation : d.K = rotationField d.o d.e
  strength : ∀ x ∈ d.S, strengthSq d.B x = 1

end IsoJoin
end QS
