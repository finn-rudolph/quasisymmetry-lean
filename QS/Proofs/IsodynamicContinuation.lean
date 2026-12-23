module

public import QS.Statements.IsodynamicContinuation
import QS.Proofs.IsodynamicContinuation_of
import QS.Proofs.JointBoozerAtlas
import QS.Proofs.FamilyTranslation
import QS.Proofs.RotationIsTranslation
import QS.Proofs.SymmetryOfMatch
import QS.Proofs.VaryingFrontier
import QS.Proofs.FiniteOrderFrontier
import QS.Proofs.FlatFrontier

/-! `IsodynamicContinuation_of` applied to the joint atlas, the three translation results and the
three frontier cases. See `statements/IsodynamicContinuation.md`. -/

public theorem QS.IsodynamicContinuation.proof : QS.IsodynamicContinuation :=
  QS.IsodynamicContinuation_of.proof
    ⟨QS.JointBoozerAtlas.proof, QS.FamilyTranslation.proof, QS.RotationIsTranslation.proof,
      QS.SymmetryOfMatch.proof, QS.VaryingFrontier.proof, QS.FiniteOrderFrontier.proof,
      QS.FlatFrontier.proof⟩
