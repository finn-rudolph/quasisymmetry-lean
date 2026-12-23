module

public import QS.Statements.RankOneCircle
import QS.Proofs.OneCircleMain
import QS.Proofs.RankOneDisk
import QS.Proofs.TransverseKernelRigidity
import QS.Proofs.BinormalMixedRigidity
import QS.Proofs.BinormalSliceRigidity

/-! Rank one gives a circle in physical units in both orientations.
`QS.OneCircle.rankOneCircle_of` applies the three rigidity results to the disk and then
`ClosedFrenetCircle` to the physical curve. -/

public theorem QS.RankOneCircle.proof : QS.RankOneCircle :=
  QS.OneCircle.rankOneCircle_of QS.RankOneDisk.proof QS.TransverseKernelRigidity.proof
    QS.BinormalMixedRigidity.proof QS.BinormalSliceRigidity.proof
