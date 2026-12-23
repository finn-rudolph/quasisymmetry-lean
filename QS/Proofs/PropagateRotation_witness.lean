module

public import QS.Statements.PropagateRotation_witness
import QS.Lib.FrenetCross
import QS.Proofs.FillingExampleResonant
import QS.Proofs.RegularAngularAction_witness
import QS.Proofs.ResonantAzimuthal_witness
import Mathlib.Tactic.NormNum

namespace QS

open FillingExample

public theorem PropagateRotation_witness.proof : PropagateRotation_witness := by
  intro p₀
  obtain ⟨b₁, l₁, _, a₁⟩ := RegularAngularAction_witness.proof p₀
  obtain ⟨b₂, l₂, a₂, _⟩ := ResonantAzimuthal_witness.proof p₀
  refine ⟨⟨Set.Ioo_subset_Ioo (by norm_num) (by norm_num), isOpen_Ioo,
    Set.ordConnected_Ioo, Set.nonempty_Ioo.mpr (by norm_num)⟩,
    b₁, l₁, a₁, isAxisCircle_Γ.1, ?_, b₂, l₂, a₂, by rw [norm_neg, isAxisCircle_Γ.1], ?_⟩
  · intro t _ x _
    rw [rotationField, sub_zero]
  · intro t _ x _
    rw [rotationField, sub_zero, cross_neg_left', Pi.neg_apply]

end QS
