module

public import QS.Statements.FiniteOrderFrontier_of_witness
import QS.Proofs.FiniteOrderCommonLine
import QS.Proofs.IsodynamicZeroPairingJoin
import QS.Proofs.IsodynamicNonzeroPairingJoin
import QS.Proofs.FiniteOrderCommonLine_witness

namespace QS

public theorem FiniteOrderFrontier_of_witness.proof : FiniteOrderFrontier_of_witness :=
  ⟨⟨FiniteOrderCommonLine.proof, IsodynamicZeroPairingJoin.proof,
      IsodynamicNonzeroPairingJoin.proof⟩, FiniteOrderCommonLine_witness.proof⟩

end QS
