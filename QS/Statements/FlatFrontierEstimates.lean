module

public import QS.Defs.FrontierErrors

@[expose] public section

namespace QS

/-- The maximum departure on each shorter slab controls the fields and sources.
The rotating mean has a quadratic bound. The six error rules hold uniformly.
See `statements/FlatFrontierEstimates.md`. -/
def FlatFrontierEstimates : Prop :=
  ∀ d : FlatCollar, d.Valid → (∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) →
    (∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Set.Ioc 0 d.ε, d.F τ ≤ C * τ ^ M) ∧
    d.VectorBound 1 d.departure ∧
    d.ScalarBound 1 (d.Ψ - d.mean) ∧ d.VectorBound 1 (d.B - d.star) ∧
    d.ScalarBound 1 (translationSigma d.B d.Z) ∧ d.ScalarBound 1 d.source ∧
    d.ClosureRules ∧
    ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Set.Ioc 0 d.ε,
      ∀ τ ∈ Set.Ioc 0 η, ∀ x ∈ d.slab τ, ‖d.rotatingMean x‖ ≤ C * d.F τ ^ (2 - γ)

end QS
