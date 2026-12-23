module

public import QS.Statements.ZeroPairingJoin_witness
import QS.Proofs.RegularAngularAction_witness
import QS.Proofs.FillingExampleResonant
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace QS

open FillingExample

public theorem ZeroPairingJoin_witness.proof : ZeroPairingJoin_witness := by
  intro p₀
  obtain ⟨band, leaves, hp, act⟩ := RegularAngularAction_witness.proof p₀
  refine ⟨band, leaves, hp, act, isAxisCircle_Γ.1,
    ⟨Set.Subset.rfl, band.label.interval_open, band.label.interval_connected,
      band.label.interval_nonempty⟩, ?_⟩
  intro t₀ _ x _ m
  have h : rotationField 0 north = cross north := by
    funext y
    rw [rotationField, sub_zero]
  rw [h, sub_self, iteratedFDeriv_zero]
  rfl

end QS
