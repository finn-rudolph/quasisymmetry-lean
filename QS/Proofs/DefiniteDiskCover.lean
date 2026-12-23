module

public import QS.Proofs.DefiniteDiskNormal
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The scaled raw disk covers the given core in the new units (`CoversCore` of
`DefiniteBoozerDisk`).

The action, generator, primitive and leaves of a raw disk (`RawCovers`) transfer to
`scaled d m e r`: `X'(l + g't, z) = e Φ_t(X(l/e, z/r))`, `g' X'_l = e K(X)`,
`d(Ψ'∘X') = (e²/m) dΨ∘X = w' dψ'` since `e²/m = r²`, and the level `ψ' = h` is the dilation of
the raw level `ψ = h/r²` (`image_level`), so `t'(h) = t(h/r²)`. -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε κ m e r : ℝ} {d : BoozerDisk}

theorem range_axis_scaled (he : e ≠ 0) (d : BoozerDisk) :
    Set.range (scaled d m e r).axis = DiskScale.dilate ⟨m, e⟩ '' Set.range d.axis := by
  rw [axis_scaled]
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨d.axis (e⁻¹ * l), ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
    refine ⟨e * l, ?_⟩
    show e • d.axis (e⁻¹ * (e * l)) = e • d.axis l
    rw [← mul_assoc, inv_mul_cancel₀ he, one_mul]

/-- The level `ψ' = h` of the scaled disk is the dilated raw level `ψ = h/r²`. -/
theorem image_level (he : e ≠ 0) (hr : r ≠ 0) (hh : ℝ) :
    (scaled d m e r).X '' {y ∈ (scaled d m e r).domain | ψ y.2 = hh} =
      DiskScale.dilate ⟨m, e⟩ '' (d.X '' {y ∈ d.domain | ψ y.2 = hh / r ^ 2}) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hψ⟩, rfl⟩
    exact ⟨d.X (coord e r y), ⟨coord e r y, ⟨(mem_domain_scaled hr y).1 hy,
      by rw [psi_coord hr, hψ]⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y₀, ⟨hy₀, hψ⟩, rfl⟩, rfl⟩
    have hcy : coord e r ((coordEquiv e r he hr).symm y₀) = y₀ :=
      (coordEquiv e r he hr).apply_symm_apply y₀
    refine ⟨(coordEquiv e r he hr).symm y₀, ⟨(mem_domain_scaled hr _).2 (by rw [hcy]; exact hy₀),
      ?_⟩, ?_⟩
    · have h1 := psi_coord (e := e) hr ((coordEquiv e r he hr).symm y₀)
      rw [hcy, hψ] at h1
      exact (div_left_inj₀ (pow_ne_zero 2 hr)).1 h1.symm
    · show e • d.X (coord e r ((coordEquiv e r he hr).symm y₀)) = e • d.X y₀
      rw [hcy]

theorem bijOn_div (hr : r ≠ 0) (δ : ℝ) :
    Set.BijOn (fun h : ℝ => h / r ^ 2) (Set.Ioo 0 (r ^ 2 * δ)) (Set.Ioo 0 δ) := by
  have hr2 : 0 < r ^ 2 := by positivity
  refine ⟨fun h hh => ⟨div_pos hh.1 hr2, ?_⟩, fun x _ y _ hxy => ?_, fun x hx => ?_⟩
  · rw [div_lt_iff₀ hr2, mul_comm]
    exact hh.2
  · exact (div_left_inj₀ hr2.ne').1 hxy
  · refine ⟨x * r ^ 2, ⟨mul_pos hx.1 hr2, ?_⟩, ?_⟩
    · rw [mul_comm]
      exact mul_lt_mul_of_pos_left hx.2 hr2
    · show x * r ^ 2 / r ^ 2 = x
      field_simp

theorem primitive_comp_scaled (he : e ≠ 0) (hr : r ≠ 0) :
    DiskScale.primitive ⟨m, e⟩ Ψ ∘ (scaled d m e r).X =
      (e ^ 2 / m) • ((Ψ ∘ d.X) ∘ (coordEquiv e r he hr : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ))) := by
  funext y
  show e ^ 2 * Ψ (DiskScale.original ⟨m, e⟩ ((scaled d m e r).X y)) / m =
    (e ^ 2 / m) * Ψ (d.X (coord e r y))
  rw [original_X_scaled he]
  ring

/-- **The scaled raw disk covers the core** in the new units. -/
theorem coversCore_scaled (h : IsRawDisk U B p κ d) (hc : RawCovers U Γ s I Φ K Ψ ε d)
    (hd : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hm : 0 < m) (hm0 : d.b 0 = m) (he : 0 < e) (hr : 0 < r) (hrel : m = e ^ 2 / r ^ 2) :
    CoversCore U Γ s I Φ K Ψ F₀ A₀ ε ⟨m, e⟩ (scaled d m e r) where
  strength_pos := hm
  length_pos := he
  strength := by
    show m ^ 2 = F₀
    rw [← hm0]
    exact axial_strength_sq h hc hd
  speed := by
    show e * d.g = e * A₀ / m
    rw [speed_eq h hc hd, hm0, mul_div_assoc]
  core := by
    rw [range_axis_scaled he.ne', hc.core]
  action z hz l t := by
    have hz0 := (mem_disk_scaled hr.ne' z).1 hz
    rw [original_X_scaled he.ne']
    show e • d.X (coord e r (l + e * d.g * t, z)) = e • Φ t (d.X (coord e r (l, z)))
    rw [coord_apply, coord_apply]
    simp only
    rw [show e⁻¹ * (l + e * d.g * t) = e⁻¹ * l + d.g * t by field_simp, hc.action _ hz0]
  generator y hy := by
    rw [Xl_scaled he.ne' hr.ne', original_X_scaled he.ne']
    show (e * d.g) • d.Xl (coord e r y) = e • K (d.X (coord e r y))
    rw [mul_smul, hc.generator _ ((mem_domain_scaled hr.ne' y).1 hy)]
  primitive y hy v := by
    rw [primitive_comp_scaled he.ne' hr.ne', fderiv_const_smul_field, Pi.smul_apply,
      ContinuousLinearEquiv.comp_right_fderiv]
    show (e ^ 2 / m) * fderiv ℝ (Ψ ∘ d.X) (coord e r y) (coord e r v) = _
    rw [hc.primitive _ ((mem_domain_scaled hr.ne' y).1 hy), w_scaled he.ne', psi_coord hr.ne']
    simp only [coord_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    subst hrel
    field_simp
  sign hh hmem := by
    rw [w_scaled he.ne']
    exact hc.sign _ ((mem_fluxes_scaled hr.ne' hh).1 hmem)
  leaves := by
    obtain ⟨t₀, ht₀, t, hmono, hbij, hleaf⟩ := hc.leaves
    have hdiv := bijOn_div hr.ne' d.δ
    refine ⟨t₀, ht₀, fun h => t (h / r ^ 2), ?_, hbij.comp hdiv, ?_⟩
    · intro x hx y hy hxy
      exact hmono (hdiv.mapsTo hx) (hdiv.mapsTo hy) (div_lt_div_of_pos_right hxy (by positivity))
    · intro hh hmem
      show _ = DiskScale.dilate ⟨m, e⟩ '' leaf (U \ Γ) s (t (hh / r ^ 2))
      rw [image_level he.ne' hr.ne', hleaf _ (hdiv.mapsTo hmem)]

end QS.DefiniteDisk
