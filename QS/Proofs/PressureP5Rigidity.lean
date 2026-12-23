module

public import QS.Statements.PressureP5Rigidity
import QS.Proofs.PressureP5Assembly
import QS.Proofs.ConicFifthSlots
import QS.Proofs.ParticularConics
import QS.Proofs.FullSpeedTest
import QS.Proofs.HalfSpeedTest
import QS.Proofs.ActiveClockField
import QS.Proofs.EarlyPairConic
import QS.Proofs.ConicCubicFrequency
import QS.Proofs.CubicFirstConic
import QS.Proofs.IndependentClockExclusion

namespace QS

/-- `PressureP5Rigidity`. On each conic subarc, Π supplies the fifth-order tests. -/
public theorem PressureP5Rigidity.proof : PressureP5Rigidity :=
  PressureP5Rigidity.of_companions ConicFifthSlots.proof ParticularConics.proof
    FullSpeedTest.proof HalfSpeedTest.proof ActiveClockField.proof EarlyPairConic.proof
    ConicCubicFrequency.proof CubicFirstConic.proof IndependentClockExclusion.proof

end QS
