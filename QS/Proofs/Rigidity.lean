module

public import QS.Statements.Rigidity
import QS.Proofs.RigidityAssembly
import QS.Proofs.AngularRigidity
import QS.Proofs.FillingBand
import QS.Proofs.InnerVariation
import QS.Proofs.InnerFilling
import QS.Proofs.IsodynamicContinuation
import QS.Proofs.QuasisymmetricMarking

/-! Proof of `QS.Rigidity` (`statements/Rigidity.md`). This module supplies the six results used by
`QS.Rigidity_of` in `RigidityAssembly`. -/

public theorem QS.Rigidity.proof : QS.Rigidity :=
  QS.Rigidity_of QS.AngularRigidity.proof QS.FillingBand.proof QS.InnerVariation.proof
    QS.InnerFilling.proof QS.IsodynamicContinuation.proof QS.QuasisymmetricMarking.proof
