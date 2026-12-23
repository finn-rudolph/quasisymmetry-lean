module

public import QS.Statements.TransverseKernelRigidity
import QS.Proofs.RankTransverseMain
import QS.Proofs.RankTransverseOpen

/-! `TransverseKernelRigidity` from the smooth periodic finish (`RankTransverseLaw`), the zero
arcs (`RankTransverseData`), the invariant laws (`RankTransverseInvariant`) and the
two local steps (`RankTransverseOpen`). -/

public theorem QS.TransverseKernelRigidity.proof : QS.TransverseKernelRigidity :=
  QS.RankTransverse.rigidity_of_invariants QS.RankTransverse.movingInvariants
    QS.RankTransverse.constantInvariants
