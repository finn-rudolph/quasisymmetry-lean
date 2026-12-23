module

public import QS.Statements.NonzeroPairingJoin_witness
import QS.Lib.FrenetCross
import QS.Proofs.ResonantAzimuthal_witness
import QS.Proofs.RotationExampleFillings

namespace QS

open FillingExample RotationExample

public theorem NonzeroPairingJoin_witness.proof : NonzeroPairingJoin_witness := by
  intro p₀
  obtain ⟨hb, hl, hr, hI⟩ := ResonantAzimuthal_witness.proof p₀
  have h := isAngularFilling_varying p₀
  refine ⟨hI, hb, hl, hr, by rw [norm_neg, isAxisCircle_Γ.1], ?_,
    ⟨isEquilibrium_mono h.equilibrium h.label.isOpen Set.sdiff_subset, h.label⟩,
    h.angular, regular_varying, fun _ hx => gradient_pressure_ne_zero p₀ hx, isAxisCircle_Γ.1, ?_⟩
  · intro t₀ _ t _ x _
    rw [rotationField, sub_zero, cross_neg_left', Pi.neg_apply]
  · intro t₀ _ t _ x _
    rw [rotationField, sub_zero]

end QS
