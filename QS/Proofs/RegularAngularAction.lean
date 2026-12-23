module

public import QS.Statements.RegularAngularAction
import QS.Proofs.JointBoozerAtlas
import QS.Proofs.RegularActionMain

/-! `RegularAngularAction` (`statements/RegularAngularAction.md`) from `JointBoozerAtlas`.

The construction and all conditions are in the `RegularAction*` modules; see
`QS.RegularAction.exists_action` (`RegularActionMain`) for the assembly and
`QS.RegularAction.IsRegularAngularAction.reverse` (`RegularActionReverse`) for the reversal
clause. The atlas is supplied by `QS.JointBoozerAtlas.proof`. -/

public theorem QS.RegularAngularAction.proof : QS.RegularAngularAction :=
  QS.RegularAction.regularAngularAction_of_atlas QS.JointBoozerAtlas.proof
