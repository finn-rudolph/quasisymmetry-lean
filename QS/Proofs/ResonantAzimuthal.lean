module

public import QS.Statements.ResonantAzimuthal
import QS.Proofs.ResonantBandLocal
import QS.Proofs.ResonantBandGlue
import QS.Proofs.ResonantBandFlow
import QS.Proofs.ResonantBandPairing
import QS.Proofs.ResonantBandField
import QS.Proofs.ResonantBandCurl

/-! `ResonantAzimuthal`: the field on a resonant band.

* nonzero constant: `ResonantBand.pairing_eq_const` (`zero_speed` and `no_common_zero` of
  `AngularDefect`);
* one line: `ResonantBand.local_rotation` glued by
  `ResonantBand.exists_rotationField_of_local`;
* unit speed and orientation by `K`: `ResonantBand.norm_eq_one_of_free` (exact stabilizer `2πℤ`);
* invariant leaves: `ResonantBand.image_leaf_eq`;
* field direction: `ResonantBand.field_eq_azimuthal`;
* current: `ResonantBand.curl_azimuthal` on the open band over `D`;
* pressure: `ResonantBand.fderiv_pressure_eq_zero` (`AngularDefect`). -/

open Filter Topology

public theorem QS.ResonantAzimuthal.proof : QS.ResonantAzimuthal := by
  intro V B p s I hband hleaves Φ K Ψ A a hact D hD hzero
  have hlab := hband.label
  obtain ⟨c, hc, hAc⟩ := QS.ResonantBand.pairing_eq_const hband hleaves hact hD hzero
  obtain ⟨o, e, hK⟩ := QS.ResonantBand.exists_rotationField_of_local hlab hD
    (QS.ResonantBand.local_rotation V B p s I hband hleaves Φ K Ψ A a hact D hD hzero)
  set W := {x | x ∈ V ∧ s x ∈ D} with hW
  have hWopen : IsOpen W := hlab.smooth.continuousOn.isOpen_inter_preimage hlab.isOpen hD.2.1
  have hmem : ∀ x ∈ V, ∀ w, Φ w x ∈ V :=
    fun x hx w => hact.action.image_eq w ▸ Set.mem_image_of_mem (Φ w) hx
  have hinv : ∀ x ∈ W, ∀ w, Φ w x ∈ W := fun x hx w =>
    ⟨hmem x hx.1 w, show s (Φ w x) ∈ D by rw [hact.label_invariant x hx.1 w]; exact hx.2⟩
  obtain ⟨t₀, ht₀⟩ := hD.2.2.2
  obtain ⟨x₀, hx₀, hsx₀⟩ : t₀ ∈ s '' V := hlab.image_eq ▸ hD.1 ht₀
  have hx₀W : x₀ ∈ W := ⟨hx₀, show s x₀ ∈ D by rw [hsx₀]; exact ht₀⟩
  have he : ‖e‖ = 1 := QS.ResonantBand.norm_eq_one_of_free (W := W) hact.action
    (fun y hy => hy.1) hinv (fun y hy => hK y hy.1 hy.2) hx₀W
  have hfield : ∀ y ∈ W, B y = (c / ‖QS.rotationField o e y‖ ^ 2) • QS.rotationField o e y :=
    fun y hy => QS.ResonantBand.field_eq_azimuthal hact hy.1 (hzero _ hy.2) (hAc _ hy.2) hc
      (hK y hy.1 hy.2)
  refine ⟨o, e, c, he, hc, ?_, fun t ht => ⟨hAc t ht, fun v =>
    QS.ResonantBand.image_leaf_eq hact.action hact.label_invariant he hK ht v, ?_⟩⟩
  · intro t ht y hy
    exact hK y hy.1 (show s y ∈ D by rw [hy.2]; exact ht)
  · intro x hx
    have hxW : x ∈ W := ⟨hx.1, show s x ∈ D by rw [hx.2]; exact ht⟩
    have hR : QS.rotationField o e x ≠ 0 := hK x hxW.1 hxW.2 ▸ hact.action.nonzero x hxW.1
    have hev : B =ᶠ[𝓝 x] fun y => (c / ‖QS.rotationField o e y‖ ^ 2) • QS.rotationField o e y :=
      eventually_of_mem (hWopen.mem_nhds hxW) hfield
    exact ⟨hR, hfield x hxW, (QS.ResonantBand.curl_congr hev).trans
      (QS.ResonantBand.curl_azimuthal o e c hR),
      QS.ResonantBand.fderiv_pressure_eq_zero hband hleaves hact hxW.1 (hzero _ hxW.2)⟩
