module

public import QS.Statements.FiniteOrderCommonLine_witness
import QS.Proofs.FiniteOrderFrontier_witness

public theorem QS.FiniteOrderCommonLine_witness.proof : QS.FiniteOrderCommonLine_witness :=
  QS.FiniteOrderFrontier_witness.below
