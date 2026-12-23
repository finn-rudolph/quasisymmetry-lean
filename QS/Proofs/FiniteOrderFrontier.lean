module

public import QS.Statements.FiniteOrderFrontier
import QS.Proofs.FiniteOrderFrontier_of
import QS.Proofs.FiniteOrderCommonLine
import QS.Proofs.IsodynamicZeroPairingJoin
import QS.Proofs.IsodynamicNonzeroPairingJoin

/-! Apply `FiniteOrderFrontier_of` to the proofs of `FiniteOrderCommonLine`,
`IsodynamicZeroPairingJoin` and `IsodynamicNonzeroPairingJoin`
(`statements/FiniteOrderFrontier.md`). -/

public theorem QS.FiniteOrderFrontier.proof : QS.FiniteOrderFrontier :=
  QS.FiniteOrderFrontier_of.proof
    ⟨QS.FiniteOrderCommonLine.proof, QS.IsodynamicZeroPairingJoin.proof,
      QS.IsodynamicNonzeroPairingJoin.proof⟩
