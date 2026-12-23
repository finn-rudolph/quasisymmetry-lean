module

public import QS.Statements.FormalRotation_witness
import QS.Proofs.CoreActionExtension_witness
import QS.Proofs.CoreRotationBasics
import QS.Proofs.FillingExampleResonant

namespace QS

open FillingExample

public theorem FormalRotation_witness.proof : FormalRotation_witness := by
  intro p₀ C
  obtain ⟨fill, _, unbounded, core, _⟩ := CoreActionExtension_witness.proof p₀ C
  refine ⟨fill, core, isAxisCircle_Γ.neg, ?_, ?_⟩
  · obtain ⟨t₀, ht₀⟩ := fill.label.interval_nonempty
    refine ⟨t₀, ht₀, ?_⟩
    intro D hD
    obtain ⟨t, ht⟩ := hD.2.2.2
    have pos : 0 < t := (hD.1 ht).1.1
    exact ⟨t, ht, neg_ne_zero.mpr (div_ne_zero one_ne_zero
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr pos).ne'))⟩
  · intro M
    obtain ⟨t, ht, bound⟩ := unbounded (-M)
    exact ⟨t, ht, neg_lt.mp bound⟩

end QS
