module

public import QS.Statements.BinormalSliceRigidity
public import QS.Statements.RankOneDisk
import QS.Lib.RankDiskFree
import QS.Proofs.RankSliceDrift
import QS.Proofs.RankSlicePhysical

/-! Both parts use the recentered R₂₁ from `RankDisk.freeIdentitiesOn` to get `4E' = -w d₃`.

* `RankSlice.part_one` uses `RankSlice.row_identities` and `RankSlice.drift_arc_S_const`. The
  evaluations `row_jets` in `RankSliceJets` use the common free cubic rows in
  `QS.Data.RankMixedCubic` from `gen/rank_mixed_disk.py`, with `e = d₃ = 0`.
* `RankSlice.part_two` also uses the slice estimate `RankSlice.slice_vanishes`.

The application to `RankOneDisk` remains available as `binormalSliceRigidity_of`.
The proof uses the free identities directly, as in `BinormalMixedRigidity`. -/

namespace QS.RankSlice

/-- `BinormalSliceRigidity` from the free identities in the second conjunct of `RankOneDisk`. -/
public theorem binormalSliceRigidity_of_free
    (free : ∀ (d : RankOne.Data) (J : Set ℝ), d.RegularOn J → d.RiccatiOn J →
      d.FreeIdentitiesOn J) : BinormalSliceRigidity :=
  ⟨part_one free, part_two free⟩

/-- `RankOneDisk` implies `BinormalSliceRigidity`. -/
public theorem binormalSliceRigidity_of (h12 : RankOneDisk) : BinormalSliceRigidity :=
  binormalSliceRigidity_of_free h12.2

end QS.RankSlice

public theorem QS.BinormalSliceRigidity.proof : QS.BinormalSliceRigidity :=
  QS.RankSlice.binormalSliceRigidity_of_free QS.RankDisk.freeIdentitiesOn
