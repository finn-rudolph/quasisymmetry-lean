module

public import QS.Defs.AngularAction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Pullback averages and the defect of an angular action. See `statements/AngularDefect.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section

/-- Coefficient λ of the field-parallel part of the current. -/
def parallelCurrentCoeff (B : E3 → E3) (x : E3) : ℝ :=
  inner ℝ (curl B x) (B x) / strengthSq B x

/-- The scalar pullback mean over one period. -/
def actionMean (Φ : ℝ → E3 → E3) (f : E3 → ℝ) (x : E3) : ℝ :=
  (∫ v in (0 : ℝ)..2 * Real.pi, f (Φ v x)) / (2 * Real.pi)

/-- The mean of the pullbacks of B♭, evaluated on the vector w at x. -/
def meanMagneticForm (B : E3 → E3) (Φ : ℝ → E3 → E3) (x w : E3) : ℝ :=
  (∫ v in (0 : ℝ)..2 * Real.pi, inner ℝ (B (Φ v x)) (fderiv ℝ (Φ v) x w)) / (2 * Real.pi)

/-- The Lie derivative of B♭ along K on a constant test vector in Euclidean space. -/
def lieMagneticForm (B K : E3 → E3) (x w : E3) : ℝ :=
  inner ℝ (fderiv ℝ B x (K x)) w + inner ℝ (B x) (fderiv ℝ K x w)

/-- The current defect h is the orbit mean of λ minus its value at the point. -/
def currentDefect (B : E3 → E3) (Φ : ℝ → E3 → E3) (x : E3) : ℝ :=
  actionMean Φ (parallelCurrentCoeff B) x - parallelCurrentCoeff B x

/-- The weighted integral r_h. This specifies the multiplier even where dΨ vanishes. -/
def defectPotential (B : E3 → E3) (Φ : ℝ → E3 → E3) (x : E3) : ℝ :=
  -(∫ v in (0 : ℝ)..2 * Real.pi, v * currentDefect B Φ (Φ v x)) / (2 * Real.pi)

/-- Coefficient h_s in the regular-label equation ℒ_K B♭ = −h_s ds. -/
def labelDefect (B : E3 → E3) (s : E3 → ℝ) (Φ : ℝ → E3 → E3) (a : ℝ → ℝ) (x : E3) : ℝ :=
  a (s x) * currentDefect B Φ x

/-- Average and transport identities on a regular band or on the full solid.
They use the spatial functions A and Ψ and require no regular label. -/
structure HasAngularIdentities (V : Set E3) (B : E3 → E3) (p : E3 → ℝ)
    (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) : Prop where
  mean_smooth : ContDiffOn ℝ ∞ (actionMean Φ (parallelCurrentCoeff B)) V
  mean_form_smooth : ∀ w : E3, ContDiffOn ℝ ∞ (fun x => meanMagneticForm B Φ x w) V
  defect_smooth : ContDiffOn ℝ ∞ (currentDefect B Φ) V
  potential_smooth : ContDiffOn ℝ ∞ (defectPotential B Φ) V
  averaged : ∀ x ∈ V, ∀ w : E3,
    fderiv ℝ (angularPairing B K) x w +
      (angularPairing B K x / strengthSq B x) * fderiv ℝ p x w +
      actionMean Φ (parallelCurrentCoeff B) x * fderiv ℝ Ψ x w = 0
  lie_eq : ∀ x ∈ V, ∀ w : E3, lieMagneticForm B K x w = -currentDefect B Φ x * fderiv ℝ Ψ x w
  defect_transport : ∀ x ∈ V, fderiv ℝ (currentDefect B Φ) x (B x) = 0
  defect_mean : ∀ x ∈ V, actionMean Φ (currentDefect B Φ) x = 0
  potential_deriv : ∀ x ∈ V, fderiv ℝ (defectPotential B Φ) x (K x) = -currentDefect B Φ x
  potential_transport : ∀ x ∈ V, fderiv ℝ (defectPotential B Φ) x (B x) = 0
  potential_mean : ∀ x ∈ V, actionMean Φ (defectPotential B Φ) x = 0
  fluctuation : ∀ x ∈ V, ∀ w : E3,
    inner ℝ (B x) w - meanMagneticForm B Φ x w = defectPotential B Φ x * fderiv ℝ Ψ x w

/-- The same identities on a regular band, plus the transported coefficient in ds
and the pointwise consequences on every leaf of zero speed. -/
structure HasRegularDefect (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ)
    (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (a : ℝ → ℝ) : Prop where
  identities : HasAngularIdentities V B p Φ K Ψ
  label_smooth : ContDiffOn ℝ ∞ (labelDefect B s Φ a) V
  label_lie_eq : ∀ x ∈ V, ∀ w : E3, lieMagneticForm B K x w = -labelDefect B s Φ a x * fderiv ℝ s x w
  label_transport : ∀ x ∈ V, fderiv ℝ (labelDefect B s Φ a) x (B x) = 0
  zero_speed : ∀ x ∈ V, a (s x) = 0 →
    fderiv ℝ (angularPairing B K) x = 0 ∧ fderiv ℝ p x = 0 ∧ currentDefect B Φ x = 0

end

end QS
