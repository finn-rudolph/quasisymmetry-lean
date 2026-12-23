module

public import QS.Proofs.DefiniteCircleAssembly
import QS.Proofs.ClosedFrenetCircle
import QS.Proofs.DefiniteBoozerDisk
import QS.Proofs.RadialTransport
import QS.Proofs.PressureRows
import QS.Proofs.PressureP5Rigidity

namespace QS

/-- The physical rows supply P5 and Π for `PressureP5Rigidity` on the whole axis. -/
public theorem DefiniteCircle.proof : DefiniteCircle :=
  DefiniteCircle.of_companions ClosedFrenetCircle.proof DefiniteBoozerDisk.proof
    RadialTransport.proof PressureRows.proof PressureP5Rigidity.proof

end QS
