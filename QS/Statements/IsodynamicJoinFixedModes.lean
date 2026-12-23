module

public import QS.Defs.IsodynamicModes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace QS

/-- At nonzero pairing each fixed nonzero mode has the full five-component bound
with exponent 3/2 up to losses, even at infinite transverse order.
See `statements/IsodynamicJoinFixedModes.md`. -/
def IsodynamicJoinFixedModes : Prop :=
  ∀ d : IsoJoin, d.Valid → d.A d.t₀ ≠ 0 → ∀ c : ℝ, d.Center c →
    ∀ (α : ℝ → ℝ) (U : Set E3), d.Adapted α U →
      ∃ r₀ > 0, ∀ r ∈ Set.Ioc 0 r₀, Metric.cthickening r d.S ⊆ U ∧
        ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ n : ℤ, n ≠ 0 → ∀ τ > (0 : ℝ),
          ∃ C > (0 : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
            ∀ x ∈ d.slab c r σ ε,
              let F := d.amplitude c r σ ε
              d.modeSize α x n ≤ if F = 0 then 0 else C * F ^ ((3 : ℝ) / 2 - τ)

end QS
