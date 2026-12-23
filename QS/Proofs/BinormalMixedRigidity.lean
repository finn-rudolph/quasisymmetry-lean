module

public import QS.Statements.BinormalMixedRigidity
import QS.Proofs.RankMixedMain
import QS.Proofs.RankMixedRows
import QS.Proofs.RankMixedMoving
import QS.Lib.RankDiskFree

/-! `BinormalMixedRigidity` uses only the free identities of `RankOneDisk`
(`RankDisk.freeIdentitiesOn`), `row32_identity` (the evaluation of `R₃₂`) and
`no_moving_arc_free` (`RankMixedMoving`), which rests on `reduced_rows` (the evaluation of
`R₂₀, R₃₁, R₄₂, R₄₃`) and `moving_arc_algebra` (projection, surface and curve steps). -/

public theorem QS.BinormalMixedRigidity.proof : QS.BinormalMixedRigidity :=
  QS.RankMixed.rigidity_of_free QS.RankDisk.freeIdentitiesOn QS.RankMixed.row32_identity
    (QS.RankMixed.no_moving_arc_free QS.RankDisk.freeIdentitiesOn)
