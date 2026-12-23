module

public import QS.Defs.AngularAction
public import QS.Defs.QuasisymmetricFilling
public import QS.Defs.RotationMatch
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Translations in a joint family and the three cases for continuing a rotation.
See `statements/FamilyTranslation.md` and `statements/VaryingFrontier.md`. -/

@[expose] public section

namespace QS

/-- Translation of the angles in one joint family by the fixed primitive vector (N,M).
There is no strength invariance condition on this direction. -/
structure IsFamilyTranslation (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) : Prop where
  family : IsJointFamily V B s I X
  coprime : Nat.Coprime M.natAbs N.natAbs
  action : IsFreeCircleAction V Φ Z
  orbit : ∀ t ∈ I, HasAngularOrbit Φ Z (X t) M N 1

/-- The scalar σ is the derivative of log |B|² along Z. -/
noncomputable def translationSigma (B Z : E3 → E3) (x : E3) : ℝ :=
  fderiv ℝ (fun y => Real.log (strengthSq B y)) x (Z x)

/-- At fixed lifted angles, the label derivatives of |B|² through order n are
independent of the angles. Order zero includes the value. -/
def HasFluxStrengthJet (B : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (t₀ : ℝ) (n : ℕ) : Prop :=
  ∀ j ≤ n, ∀ u u' : ℝ × ℝ,
    iteratedDeriv j (fun t => strengthSq B (X t u)) t₀ =
      iteratedDeriv j (fun t => strengthSq B (X t u')) t₀

/-- The translation agrees with the rotation on one side of the joining torus.
Either side in the label order is allowed. -/
structure FrontierSetting (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ) :
    Prop where
  band : IsRegularBand V B p s I
  quasisymmetric : ∀ t ∈ I, IsQuasisymmetricOn (leaf V s t) B s
  translation : IsFamilyTranslation V B s I X M N Φ Z
  unit : ‖e‖ = 1
  mem : t₀ ∈ I
  known : MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e ∨
    MatchesRotationOn V s (I ∩ Set.Ioi t₀) Z o e

/-- The given generator matches the same rotation on an open interval about t₀. -/
def FrontierSetting.Continues (V : Set E3) (s : E3 → ℝ) (I : Set ℝ) (Z : E3 → E3)
    (o e : E3) (t₀ : ℝ) : Prop :=
  ∃ E : Set ℝ, IsBandInterval I E ∧ t₀ ∈ E ∧ MatchesRotationOn V s E Z o e

end QS
