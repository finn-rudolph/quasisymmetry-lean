module

public import QS.Statements.IsodynamicJoinGeometry_witness
import QS.Proofs.FlatFrontier_witness

namespace QS

public theorem IsodynamicJoinGeometry_witness.proof : IsodynamicJoinGeometry_witness := by
  obtain ⟨V, B, p, s, I, X, M, N, Φ, Z, o, e, h, below, unit, jet⟩ :=
    FlatFrontier_witness.below
  exact ⟨V, B, p, s, I, X, M, N, Φ, Z, o, e, h, below, unit, jet 1⟩

end QS
