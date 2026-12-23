module

public import QS.Proofs.RegularActionLeaf

/-! Smoothness of the action of `RegularAngularAction` (`statements/RegularAngularAction.md`).

Near every leaf there is a smooth joint family `Y` on a band interval `D` with a fixed
primitive pair (parts 1 and 3 of `JointBoozerAtlas`). By the orientation clause the action is
the straight translation `Y_t(u) ↦ Y_t(u + v k)` with one `k` for all `t ∈ D`, so
`contDiffOn_orbit` makes it smooth on `ℝ × (V ∩ s⁻¹ D)`, an open set. These sets cover
`ℝ × V`. -/

@[expose] public section

namespace QS.RegularAction

open scoped ContDiff
open JointBoozer

namespace Setting

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
  {M N : ℝ → ℤ} {ε : ℝ → ℝ} {U : E3 → ℝ × ℝ}

/-- **Smoothness of the action**, from local smooth families with fixed primitive pairs. -/
theorem act_smooth (h : Setting V B p s I X M N ε U)
    (hloc : ∀ t ∈ I, ∃ D : Set ℝ, IsBandInterval I D ∧ t ∈ D ∧
      ∃ Y : ℝ → ℝ × ℝ → E3, IsJointFamily V B s D Y)
    (hfix : HasFixedPhaseLine V B s I) :
    ContDiffOn ℝ ∞ (Function.uncurry (act V s X M N ε U)) (Set.univ ×ˢ V) := by
  rintro ⟨v, x⟩ ⟨-, hx⟩
  obtain ⟨D, hD, htD, Y, hY⟩ := hloc (s x) (h.mem_I hx)
  obtain ⟨M', N', hph, -⟩ := hfix D hD Y hY
  obtain ⟨ε', -, hO⟩ := h.orientation D hD Y hY M' N' hph
  have hΦ : ∀ t ∈ D, ∀ u : ℝ × ℝ, ∀ v : ℝ,
      act V s X M N ε U v (Y t u) = Y t (u + v • (ε' • ((N' : ℝ), (M' : ℝ)))) :=
    fun t ht u v => ((hO t ht) u).2 v
  have hc := contDiffOn_orbit h.frame hD.2.1 hY (ε' • ((N' : ℝ), (M' : ℝ))) hΦ
  have hW : IsOpen (V ∩ s ⁻¹' D) :=
    h.frame.label.continuousOn.isOpen_inter_preimage h.frame.isOpen hD.2.1
  have hmem : (v, x) ∈ (Set.univ : Set ℝ) ×ˢ (V ∩ s ⁻¹' D) := ⟨trivial, hx, htD⟩
  exact (hc.contDiffAt ((isOpen_univ.prod hW).mem_nhds hmem)).contDiffWithinAt

end Setting

end QS.RegularAction
