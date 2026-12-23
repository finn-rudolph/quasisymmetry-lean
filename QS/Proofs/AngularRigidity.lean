module

public import QS.Statements.AngularRigidity
import QS.Proofs.AngularAssembly
import QS.Proofs.RegularAngularAction
import QS.Proofs.CoreActionExtension
import QS.Proofs.PrimitiveRanks
import QS.Proofs.ZeroHessianCircle
import QS.Proofs.RankOneCircle
import QS.Proofs.DefiniteCircle
import QS.Proofs.CircleRotation
import QS.Proofs.PropagateRotation

/-! The eight ingredients of `AngularRigidity` are combined by `angularRigidity_of_parts` in
`QS.Proofs.AngularAssembly`. -/

public theorem QS.AngularRigidity.proof : QS.AngularRigidity :=
  QS.angularRigidity_of_parts QS.RegularAngularAction.proof QS.CoreActionExtension.proof
    QS.PrimitiveRanks.proof QS.ZeroHessianCircle.proof QS.RankOneCircle.proof
    QS.DefiniteCircle.proof QS.CircleRotation.proof QS.PropagateRotation.proof
