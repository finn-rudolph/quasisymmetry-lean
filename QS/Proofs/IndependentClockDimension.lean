module

public import QS.Statements.IndependentClockDimension
import QS.Proofs.IndependentClockDimensionAssembly
import QS.Proofs.IndependentClockDimensionConic
import QS.Proofs.IndependentClockDimensionNorm
import QS.Proofs.IndependentClockDimensionThirdBound

open QS.IndependentClock in
public theorem QS.IndependentClockDimension.proof : QS.IndependentClockDimension :=
  QS.IndependentClockDimension.of_comparisons fun h =>
    ⟨norm_bound h,conic_bound h,third_bound h⟩
