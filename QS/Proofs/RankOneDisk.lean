module

public import QS.Statements.RankOneDisk
import QS.Lib.RankDiskPhysical
import QS.Lib.RankDiskFree

/-! Proof of `RankOneDisk` (`statements/RankOneDisk.md`).

The statement is a conjunction.

* The physical conclusion is split in `QS.Lib.RankDiskPhysical` into the construction of the
  normalized disk with its gauge (`RankDisk.exists_gauged_disk`) and the finite equations on any
  gauged strength disk (`RankDisk.hasRows_of_isStrengthDisk`).
* The free identities on arbitrary data are `RankDisk.freeIdentitiesOn` in `QS.Lib.RankDiskFree`. -/

public theorem QS.RankOneDisk.proof : QS.RankOneDisk := by
  refine ⟨?_, fun d J hreg hric => QS.RankDisk.freeIdentitiesOn d J hreg hric⟩
  intro U Γ B p s I hfill Φ K Ψ A a F₀ A₀ Ψ₀ ε hcore hsig
  obtain ⟨c, d, hcov, hdiag, hbranch⟩ :=
    QS.RankDisk.exists_gauged_disk U Γ B p s I hfill Φ K Ψ A a F₀ A₀ Ψ₀ ε hcore hsig
  exact ⟨c, d, hcov, QS.RankDisk.hasRows_of_isStrengthDisk hcov.disk hdiag hbranch⟩
