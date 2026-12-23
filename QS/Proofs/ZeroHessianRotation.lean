module

public import QS.Statements.ZeroHessianRotation
import QS.Proofs.CoreZeroOpen
import QS.Proofs.AngularDefect
import QS.Proofs.MagneticTimeAnalytic
import QS.Proofs.NonzeroPairingJoin
import QS.Proofs.PrimitiveRanks
import QS.Proofs.ResonantAzimuthal
import QS.Proofs.SingularDefectBounds

/-! `ZeroHessianRotation` gives local rotation at a circular zero-Hessian
core. The analytic lemmas are in `CoreZeroOpen`. -/

namespace QS

public theorem ZeroHessianRotation.proof : ZeroHessianRotation :=
  CoreZero.Background.reduce NonzeroPairingJoin.proof ResonantAzimuthal.proof
    PrimitiveRanks.proof AngularDefect.proof SingularDefectBounds.proof
    (CoreZero.Background.exclude MagneticTimeAnalytic.proof)

end QS
