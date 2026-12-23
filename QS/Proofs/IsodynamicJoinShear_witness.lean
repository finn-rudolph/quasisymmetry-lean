module

public import QS.Statements.IsodynamicJoinShear_witness
import QS.Proofs.FlatFrontier_witness

namespace QS

public theorem IsodynamicJoinShear_witness.proof : IsodynamicJoinShear_witness := by
  obtain ⟨V, B, p, s, I, X, M, N, Φ, Z, o, e, h, below, unit, jet⟩ :=
    FlatFrontier_witness.below
  exact ⟨V, B, p, s, I, X, M, N, Φ, Z, o, e, h, below, unit, jet 2⟩

end QS
