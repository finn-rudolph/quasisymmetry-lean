module

public import QS.Statements.IndependentClockExclusion_witness
import QS.Proofs.ClockLinearExample
import QS.Proofs.ClockQuadraticExample

public theorem QS.IndependentClockExclusion_witness.proof : QS.IndependentClockExclusion_witness :=
  ⟨QS.ClockLinearExample.exclusion, QS.ClockQuadraticExample.independent⟩
