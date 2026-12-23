module

public import QS.Defs.RankEstimates

@[expose] public section

namespace QS

/-- The primitive has one transverse signature around the core. Rank zero gives
cubic estimates and identity linear return. Positive rank gives a signed label.
See `statements/PrimitiveRanks.md`. -/
def PrimitiveRanks : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ : ℝ),
        HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
          (∀ x ∈ Γ, ∀ X : ℝ × ℝ × ℝ → E3, IsOrbitProduct U Φ x X →
            ∃ (q j : ℝ × ℝ → ℝ) (Z : ℝ × ℝ → ℝ × ℝ),
              HasHamiltonianProjection B K Ψ X q j Z ∧ q (0, 0) = A₀⁻¹) ∧
          HasCoreEstimates U Γ B p s I Φ K Ψ a ∧
          ∃ (d : ℕ) (σ : ℝ), HasPrimitiveSignature Γ K Ψ d σ ∧
            (d = 0 → HasZeroRankData U Γ B p K Ψ) ∧
            (d ≠ 0 → HasSignedLabel U Γ B p s I K Ψ a Ψ₀ σ)

end QS
