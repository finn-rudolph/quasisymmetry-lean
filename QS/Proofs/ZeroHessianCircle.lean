module

public import QS.Statements.ZeroHessianCircle
import QS.Proofs.ZeroCircleAssembly
import QS.Proofs.ClosedFrenetCircle
import QS.Proofs.ZeroHessianMoments
import QS.Proofs.PeriodicMomentRigidity

/-! `QS.ZeroCircle.zeroHessianCircle_of` applied to the proofs of `ClosedFrenetCircle`,
`ZeroHessianMoments` and `PeriodicMomentRigidity`. -/

public theorem QS.ZeroHessianCircle.proof : QS.ZeroHessianCircle :=
  QS.ZeroCircle.zeroHessianCircle_of QS.ClosedFrenetCircle.proof QS.ZeroHessianMoments.proof
    QS.PeriodicMomentRigidity.proof
