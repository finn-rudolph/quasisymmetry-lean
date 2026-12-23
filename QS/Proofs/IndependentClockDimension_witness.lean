module

public import QS.Statements.IndependentClockDimension_witness
import QS.Proofs.ClockLinearExample
import QS.Proofs.IndependentExample

public theorem QS.IndependentClockDimension_witness.proof : QS.IndependentClockDimension_witness :=
  ⟨QS.ClockLinearExample.dimension, QS.IndependentExample.witness⟩
