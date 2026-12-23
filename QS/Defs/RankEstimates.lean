module

public import QS.Defs.ActionAverage
public import QS.Defs.NormalJets
public import QS.Defs.OrbitDisk
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Uniform estimates at the core and the consequences of each Hessian rank.
See `statements/PrimitiveRanks.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- Derivative along B, used for the estimates on Bλ and BF. -/
noncomputable def magneticDerivative (B : E3 → E3) (f : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ f x (B x)

/-- The uniform estimates hold even at zero speed. The secant assertion on
nonzero-speed leaves is written without dividing by a strength difference. -/
def HasCoreEstimates (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (a : ℝ → ℝ) : Prop :=
  let F := strengthSq B
  let L := parallelCurrentCoeff B
  let Lbar := actionMean Φ L
  ∃ t₀ ∈ I, ∃ C : ℝ, 0 < C ∧
    (∀ x ∈ inside U Γ s t₀,
      ‖fderiv ℝ p x‖ + ‖fderiv ℝ (angularPairing B K) x‖ ≤ C * ‖fderiv ℝ Ψ x‖ ∧
      |magneticDerivative B L x| ≤ C * |magneticDerivative B F x|) ∧
    ∀ t ∈ I, t ≤ t₀ → a t ≠ 0 →
      ∀ x ∈ leaf (U \ Γ) s t, ∀ y ∈ leaf (U \ Γ) s t,
        |Lbar x - Lbar y| ≤ C * |(F x)⁻¹ - (F y)⁻¹|

/-- The cubic term vanishes, six quantities are of transverse order at least
three, and magnetic monodromy is the identity on the normal quotient. -/
structure HasZeroRankData (U Γ : Set E3) (B : E3 → E3) (p : E3 → ℝ)
    (K : E3 → E3) (Ψ : E3 → ℝ) : Prop where
  cubic : ∀ x ∈ Γ, iteratedFDeriv ℝ 3 Ψ x = 0
  estimates :
    let A := angularPairing B K
    ∃ W : Set E3, IsOpen W ∧ Γ ⊆ W ∧ W ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ W, 0 < A x ∧
        ‖fderiv ℝ Ψ x‖ + ‖fderiv ℝ p x‖ + ‖fderiv ℝ A x‖ +
          |magneticDerivative B (strengthSq B) x| +
          |magneticDerivative B (parallelCurrentCoeff B) x| +
          ‖boozerField B x - (A x)⁻¹ • K x‖ ≤ C * Metric.infDist x Γ ^ 3
  linear_return : HasIdentityTransverseReturn Γ B

/-- At positive rank the sign from the Hessian gives an increasing regular
label off Γ and smooth one-sided profiles including their values on Γ. -/
def HasSignedLabel (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (K : E3 → E3) (Ψ : E3 → ℝ) (a : ℝ → ℝ) (Ψ₀ σ : ℝ) : Prop :=
  let u := fun x => σ * (Ψ x - Ψ₀)
  ∃ t₁ ∈ I, ∃ (g AP P : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
    StrictMonoOn g (I ∩ Set.Iic t₁) ∧
    (∀ t ∈ I ∩ Set.Iic t₁, 0 < σ * a t) ∧
    (∀ x ∈ inside U Γ s t₁ \ Γ, 0 < u x ∧ fderiv ℝ u x ≠ 0 ∧ u x = g (s x)) ∧
    ContDiffOn ℝ ∞ AP (Set.Ico 0 δ) ∧ ContDiffOn ℝ ∞ P (Set.Ico 0 δ) ∧
    ∀ x ∈ inside U Γ s t₁,
      u x ∈ Set.Ico 0 δ ∧ angularPairing B K x = AP (u x) ∧ p x = P (u x)

end QS
