module

public import QS.Statements.ResonantAzimuthal_witness
import QS.Proofs.RegularActionReverse
import QS.Proofs.RotationExampleFillings

namespace QS

open FillingExample RotationExample

public theorem ResonantAzimuthal_witness.proof : ResonantAzimuthal_witness := by
  intro p₀
  have h := isAngularFilling_resonant p₀
  refine ⟨⟨isEquilibrium_mono h.equilibrium h.label.isOpen Set.sdiff_subset, h.label⟩,
    h.angular, ?_, Set.Subset.rfl, h.label.interval_open, h.label.interval_connected,
    h.label.interval_nonempty⟩
  simpa only [Pi.neg_def, sub_zero, neg_zero] using
    RegularAction.IsRegularAngularAction.reverse regular_resonant 0

end QS
