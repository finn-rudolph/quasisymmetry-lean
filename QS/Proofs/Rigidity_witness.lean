module

public import QS.Statements.Rigidity_witness
import QS.Proofs.RigidityScope
import QS.Proofs.FillingExampleFillings

/-! Proof of the witness of `QS.Rigidity` from the resonant field of `isAngularFilling_resonant` in
`QS.Proofs.FillingExampleFillings`. The label of that filling takes exactly the
values in `(0, 1/4)`, and the strength profile of each resonant chart is smooth. -/

namespace QS

open FillingExample

theorem image_s : s '' (U \ Γ) = I := (isAngularFilling_resonant 0).label.image_eq

theorem isFluxLabel_resonant : IsFluxLabel U Γ resonant s := by
  have h := isAngularFilling_resonant 0
  have hI : ∀ x ∈ U \ Γ, s x ∈ I := fun x hx => image_s ▸ Set.mem_image_of_mem s hx
  exact {
    smooth := h.label.smooth
    pos := fun x hx => (hI x hx).1
    bounded := ⟨1 / 4, fun x hx => (hI x hx).2.le⟩
    regular := h.label.regular
    tangent := h.label.tangent
    compact := fun t ht => h.label.compact t (image_s ▸ ht)
    connected := fun t ht => h.label.connected t (image_s ▸ ht)
    enclosed := fun t ht => h.enclosed t (image_s ▸ ht)
    small := fun ε hε => by
      have ht : min ε (1 / 4) / 2 ∈ I := by
        have h1 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
        have h2 : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
        exact ⟨by positivity, by linarith⟩
      rw [← image_s] at ht
      obtain ⟨x, hx, hxt⟩ := ht
      refine ⟨x, hx, ?_⟩
      have h1 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
      have h2 : min ε (1 / 4) ≤ ε := min_le_left _ _
      rw [hxt]; linarith
    shrinking := fun W hW hΓ => by
      obtain ⟨t, ht, hsub⟩ := h.shrinking W hW hΓ
      exact ⟨t, ht.1, fun x hx hlt => hsub (Or.inr ⟨hx, hlt.le⟩)⟩ }

theorem isQuasisymmetricFilling_resonant (p₀ : ℝ) :
    IsQuasisymmetricFilling U Γ resonant (fun _ => p₀) s := by
  have h := isAngularFilling_resonant p₀
  exact {
    solid := h.solid
    equilibrium := {
      isOpen := h.equilibrium.isOpen
      field_smooth := h.equilibrium.field_smooth
      pressure_smooth := h.equilibrium.pressure_smooth
      solenoidal := h.equilibrium.solenoidal
      balance := h.equilibrium.balance }
    nonzero := h.equilibrium.nonzero
    axis := h.axis
    label := isFluxLabel_resonant
    quasisymmetric := fun t ht => by
      rw [image_s] at ht
      obtain ⟨h0, h1⟩ := sqrt_bounds ht
      rw [leaf_sqrt ht]
      exact ⟨resChart √t, 1, 0, resStrength √t, isJointChart_res h0 h1, by decide,
        contDiff_resStrength h0.le (by linarith), (hasPrimitivePhase_res h0 h1).2.1,
        (hasPrimitivePhase_res h0 h1).2.2.2⟩ }

public theorem Rigidity_witness.proof : Rigidity_witness := by
  refine ⟨isQuasisymmetricFilling_resonant, image_s, isAxisCircle_Γ, ?_, fun t ht => ?_⟩
  · rw [image_s]; exact isRotationSymmetry_resonant
  · rw [image_s] at ht
    obtain ⟨X, b, hrep, hmark, -⟩ := resonant_leaf ht
    exact ⟨hrep.not_hasConstantStrength, hrep.hasPreferredPhase hmark⟩

end QS
