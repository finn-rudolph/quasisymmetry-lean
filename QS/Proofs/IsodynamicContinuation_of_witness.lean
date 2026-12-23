module

public import QS.Statements.IsodynamicContinuation_of_witness
import QS.Proofs.JointBoozerAtlas
import QS.Proofs.FamilyTranslation
import QS.Proofs.RotationIsTranslation
import QS.Proofs.SymmetryOfMatch
import QS.Proofs.VaryingFrontier
import QS.Proofs.FiniteOrderFrontier
import QS.Proofs.FlatFrontier
import QS.Proofs.IsodynamicContinuation_witness

namespace QS

/-- This witness inherits exactly the proofs of the seven premises and the `IsodynamicContinuation`
example. -/
public theorem IsodynamicContinuation_of_witness.proof : IsodynamicContinuation_of_witness :=
  ⟨⟨JointBoozerAtlas.proof, FamilyTranslation.proof, RotationIsTranslation.proof,
    SymmetryOfMatch.proof, VaryingFrontier.proof, FiniteOrderFrontier.proof,
    FlatFrontier.proof⟩, IsodynamicContinuation_witness.proof⟩

end QS
