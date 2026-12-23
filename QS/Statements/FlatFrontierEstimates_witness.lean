module

public import QS.Defs.FlatCollar

@[expose] public section

namespace QS

/-- The unit-strength shell with poloidal flux as label has zero departure.
See `statements/FlatFrontierEstimates.md`. -/
def FlatFrontierEstimates_witness : Prop :=
  ∃ d : FlatCollar, d.Valid ∧ d.t₀ = 0 ∧ Set.EqOn d.s d.Ψ d.V ∧
    Set.EqOn d.Z (rotationField d.o d.e) d.V ∧
    (∀ x ∈ d.V, strengthSq d.B x = 1 ∧ angularPairing d.B d.Z x ≠ 0) ∧
    (∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) ∧
    ∀ τ ∈ Set.Ioc 0 d.ε, d.F τ = 0

end QS
