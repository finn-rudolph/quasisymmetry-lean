module

public import QS.Defs.RegularBand
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.LinearAlgebra.Determinant

/-! Action data on an open band and on a filled solid. See `statements/RegularAngularAction.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- Squared magnetic strength, denoted by F. -/
noncomputable def strengthSq (B : E3 → E3) (x : E3) : ℝ := ‖B x‖ ^ 2

/-- The spatial pairing A, including at points without a regular label. -/
noncomputable def angularPairing (B K : E3 → E3) (x : E3) : ℝ := inner ℝ (B x) (K x)

/-- A smooth free circle action in real time, with generator K and exact period 2π. -/
structure IsFreeCircleAction (V : Set E3) (Φ : ℝ → E3 → E3) (K : E3 → E3) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry Φ) (Set.univ ×ˢ V)
  generator_smooth : ContDiffOn ℝ ∞ K V
  nonzero : ∀ x ∈ V, K x ≠ 0
  image_eq : ∀ v : ℝ, Φ v '' V = V
  zero : ∀ x ∈ V, Φ 0 x = x
  add : ∀ x ∈ V, ∀ v w : ℝ, Φ (v + w) x = Φ v (Φ w x)
  free : ∀ x ∈ V, ∀ v : ℝ, Φ v x = x ↔ SameAngle v 0
  velocity : ∀ x ∈ V, ∀ v : ℝ, HasDerivAt (fun w => Φ w x) (K (Φ v x)) v

/-- Spatial primitive, meaningful also across a singular end of the label. -/
structure IsActionPrimitive (V : Set E3) (B K : E3 → E3) (Ψ : E3 → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ Ψ V
  gradient_eq : ∀ x ∈ V, gradient Ψ x = cross (B x) (K x)

/-- The primitive on a regular band comes from a smooth antiderivative of the speed. -/
def HasRadialPrimitive (V : Set E3) (s : E3 → ℝ) (I : Set ℝ) (Ψ : E3 → ℝ) (a : ℝ → ℝ) : Prop :=
  ∃ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ I ∧ (∀ t ∈ I, HasDerivAt ψ (a t) t) ∧
    ∀ x ∈ V, Ψ x = ψ (s x)

/-- Lifted angular translation for a given choice of sign ε of the primitive direction. -/
def HasAngularOrbit (Φ : ℝ → E3 → E3) (K : E3 → E3) (X : ℝ × ℝ → E3)
    (M N : ℤ) (ε : ℝ) : Prop :=
  let k := ε • ((N : ℝ), (M : ℝ))
  ∀ u : ℝ × ℝ, K (X u) = fderiv ℝ X u k ∧ ∀ v : ℝ, Φ v (X u) = X (u + v • k)

/-- One regular angular action on the entire band. Its orientation is consistent
in each smooth family with a fixed primitive phase. -/
structure IsRegularAngularAction (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ)
    (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) : Prop where
  action : IsFreeCircleAction V Φ K
  orbit : ∀ t ∈ I, ∀ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
    IsPrimitiveRepresentation (leaf V s t) B s X M N b →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ HasAngularOrbit Φ K X M N ε
  orientation : ∀ D : Set ℝ, IsBandInterval I D →
    ∀ X : ℝ → ℝ × ℝ → E3, IsJointFamily V B s D X →
      ∀ M N : ℤ, HasFamilyPhase B D X M N →
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ D, HasAngularOrbit Φ K (X t) M N ε
  label_invariant : ∀ x ∈ V, ∀ v : ℝ, s (Φ v x) = s x
  strength_invariant : ∀ x ∈ V, ∀ v : ℝ, strengthSq B (Φ v x) = strengthSq B x
  field_invariant : ∀ x ∈ V, ∀ v : ℝ, fderiv ℝ (Φ v) x (B x) = B (Φ v x)
  volume_invariant : ∀ x ∈ V, ∀ v : ℝ, LinearMap.det (fderiv ℝ (Φ v) x).toLinearMap = 1
  tangent : ∀ x ∈ V, fderiv ℝ s x (K x) = 0
  strength_deriv : ∀ x ∈ V, fderiv ℝ (strengthSq B) x (K x) = 0
  commute : ∀ x ∈ V, VectorField.lieBracket ℝ K B x = 0
  solenoidal : ∀ x ∈ V, divergence K x = 0
  pairing_smooth : ContDiffOn ℝ ∞ A I
  speed_smooth : ContDiffOn ℝ ∞ a I
  no_common_zero : ∀ t ∈ I, A t ≠ 0 ∨ a t ≠ 0
  primitive : IsActionPrimitive V B K Ψ
  radial : HasRadialPrimitive V s I Ψ a
  pairing : ∀ x ∈ V, angularPairing B K x = A (s x)
  speed : ∀ x ∈ V, gradient Ψ x = a (s x) • gradient s x
  decomposition : ∀ x ∈ V,
    strengthSq B x • K x = A (s x) • B x + a (s x) • cross (gradient s x) (B x)

/-- The given action and primitive are smooth on the solid. Only the punctured
region has regular label and profile conditions. -/
structure IsExtendedAngularAction (U Γ : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ)
    (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) : Prop where
  regular : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a
  action : IsFreeCircleAction U Φ K
  primitive : IsActionPrimitive U B K Ψ

end QS
