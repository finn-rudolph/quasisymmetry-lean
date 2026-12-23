module

public import QS.Statements.RadialTransport
import QS.Proofs.DiskRadialForce
import QS.Proofs.DiskRadialStep
import QS.Proofs.DiskRadialSplit

/-! Proof of `RadialTransport` (`statements/RadialTransport.md`).

* `DiskRadial.hasRadialForce` (`QS/Proofs/DiskRadialForce.lean`): the force equation, its
  angular mean, the form with `+ω_ψ I`, and `⟨β⟩` a smooth profile.
* `DiskRadial.gauge_step` (`QS/Proofs/DiskRadialStep.lean`): the change `θ̃ = θ + c q`,
  `l̃ = l + V(ψ)` with `c = -c03`.
* `DiskRadial.split` (`QS/Proofs/DiskRadialSplit.lean`): for a disk in the gauges, the
  particular term, the transported difference `H`, and the pairs of the abstract jet theorem
  `DiskRadial.transported_pairs` (`QS/Proofs/DiskRadialJets.lean`). -/

public theorem QS.RadialTransport.proof : QS.RadialTransport := by
  intro U B p d hd
  have hF := QS.DiskRadial.hasRadialForce hd
  exact ⟨hF, QS.DiskRadial.gauge_step hd hF, fun hg => QS.DiskRadial.split hd hF hg⟩
