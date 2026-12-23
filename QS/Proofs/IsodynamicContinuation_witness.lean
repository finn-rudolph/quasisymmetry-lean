module

public import QS.Statements.IsodynamicContinuation_witness
import QS.Proofs.Rigidity_witness
import QS.Proofs.JointBoozerAtlas_witness
import QS.Proofs.FillingExampleFillings

namespace QS

open FillingExample

public theorem IsodynamicContinuation_witness.proof : IsodynamicContinuation_witness := by
  intro p₀
  let V := U \ Γ
  let D := Set.Ioo (1 / 16 : ℝ) (3 / 16)
  obtain ⟨hq, hi, hc, _, _⟩ := Rigidity_witness.proof
  have hD : IsBandInterval I D := by
    refine ⟨Set.Ioo_subset_Ioo (by norm_num) (by norm_num), isOpen_Ioo,
      Set.ordConnected_Ioo, Set.nonempty_Ioo.mpr (by norm_num)⟩
  have hmem : ∀ v : ℝ, ∀ x ∈ {y ∈ V | s y ∈ D}, rotatePoint 0 north v x ∈ {y ∈ V | s y ∈ D} := by
    rintro v x ⟨⟨hx, hxΓ⟩, hxs⟩
    refine ⟨⟨?_, fun h => hxΓ ((mem_Γ_rot_iff v x).1 h)⟩, ?_⟩
    · change s _ < 1 / 4
      rw [s_rot]
      exact hx
    · rw [s_rot]
      exact hxs
  refine ⟨(JointBoozerAtlas_witness.proof p₀).1, ?_, hc.1, hD, ?_, ?_⟩
  · rw [← hi]
    exact (hq p₀).quasisymmetric
  · intro v
    rw [Set.sdiff_empty]
    refine ⟨image_rot_of_invariant hmem v, fun x _ => resonant_rot v x, fun t _ => ?_⟩
    apply image_rot_of_invariant
    rintro w x ⟨hx, hxt⟩
    exact ⟨hmem w x hx, (s_rot w x).trans hxt⟩
  · intro t ht
    obtain ⟨X, b, hr, _, hφ⟩ := resonant_leaf ht
    exact ⟨X, b, hr, hφ⟩

end QS
