module

public import QS.Proofs.DefiniteDiskScale
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The scaled raw disk is a normalized Boozer disk of `DefiniteBoozerDisk` that covers the given
core.

`isBoozerDisk_scaled`: for a raw disk with `m = b(0) > 0`, `e, r > 0`, `m = e²/r²` and `κ = r m`,
`scaled d m e r` satisfies every clause of `IsBoozerDisk` for `B/m`, `p/m²` on `e·U`.
`coversCore_scaled`: with the raw covering data, `CoversCore` holds for the scale `⟨m, e⟩`.
The axial facts `G(0) = b(0)`, `b(0)² = F₀` and `g = A₀/b(0)` come from `B = X_l/S` on the axis. -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε κ m e r : ℝ} {d : BoozerDisk}

/-! ### The axis of a raw disk -/

theorem norm_Xl_axis (h : IsRawDisk U B p κ d) (l : ℝ) : ‖d.Xl (l, 0)‖ = 1 := by
  rw [← (hasDerivAt_axis h.smooth h.flux_pos l).deriv]
  exact h.unit_speed l

theorem W_axis (d : BoozerDisk) (l : ℝ) : d.W (l, 0) = d.Xl (l, 0) := by
  simp [W]

theorem field_axis (h : IsRawDisk U B p κ d) (l : ℝ) :
    B (d.X (l, 0)) = (d.S (l, 0))⁻¹ • d.Xl (l, 0) := by
  rw [h.contravariant _ (axis_mem_domain h.flux_pos l), W_axis]

theorem S_axis (h : IsRawDisk U B p κ d) (l : ℝ) : (d.S (l, 0))⁻¹ = d.b 0 := by
  have h1 := h.strength _ (axis_mem_domain h.flux_pos l)
  have hS := h.positive _ (axis_mem_domain h.flux_pos l)
  rw [field_axis h, norm_smul, norm_Xl_axis h, mul_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hS)] at h1
  exact h1

theorem b_zero_pos (h : IsRawDisk U B p κ d) : 0 < d.b 0 :=
  h.strength_pos 0 (zero_mem_disk h.flux_pos)

/-- `G(0) = b(0)`: on the axis `B = X_l/S` with `|X_l| = 1`. -/
theorem axial_G (h : IsRawDisk U B p κ d) : d.G 0 = d.b 0 := by
  have h1 := h.longitudinal _ (axis_mem_domain h.flux_pos 0)
  rw [field_axis h, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_Xl_axis h, one_pow,
    mul_one, S_axis h] at h1
  have h0 : ψ ((0 : ℝ), (0 : ℝ × ℝ)).2 = 0 := by simp [ψ, q]
  rw [h0] at h1
  exact h1.symm

theorem axis_mem (hc : RawCovers U Γ s I Φ K Ψ ε d) (l : ℝ) : d.X (l, 0) ∈ Γ := by
  rw [← hc.core]
  exact ⟨l, rfl⟩

/-- `b(0)² = F₀`. -/
theorem axial_strength_sq (h : IsRawDisk U B p κ d) (hc : RawCovers U Γ s I Φ K Ψ ε d)
    (hd : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) : d.b 0 ^ 2 = F₀ := by
  have h1 := hd.axial.strength_eq _ (axis_mem hc 0)
  rw [strengthSq, h.strength _ (axis_mem_domain h.flux_pos 0)] at h1
  exact h1

/-- `g = A₀/b(0)`: one turn of the action is the full axis. -/
theorem speed_eq (h : IsRawDisk U B p κ d) (hc : RawCovers U Γ s I Φ K Ψ ε d)
    (hd : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) : d.g = A₀ / d.b 0 := by
  have hgen := hc.generator _ (axis_mem_domain h.flux_pos 0)
  rw [hd.generator _ (axis_mem hc 0)] at hgen
  have hn := congrArg norm hgen
  rw [norm_smul, norm_smul, norm_Xl_axis h, h.strength _ (axis_mem_domain h.flux_pos 0),
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h.g_pos,
    abs_of_pos (div_pos hd.pairing_pos hd.axial.positive), mul_one] at hn
  have hb := b_zero_pos h
  rw [hn, ← axial_strength_sq h hc hd]
  show A₀ / d.b (0 : ℝ × ℝ) ^ 2 * d.b (0 : ℝ × ℝ) = A₀ / d.b 0
  field_simp

/-! ### The normalized disk -/

theorem mapsTo_coord (hr : r ≠ 0) :
    Set.MapsTo (coord e r) (scaled d m e r).domain d.domain :=
  fun y hy => (mem_domain_scaled hr y).1 hy

theorem mapsTo_flux (hr : r ≠ 0) :
    Set.MapsTo (fun h : ℝ => h / r ^ 2) (scaled d m e r).fluxes d.fluxes :=
  fun h hh => (mem_fluxes_scaled hr h).1 hh

theorem contDiffOn_flux {f : ℝ → ℝ} (hr : r ≠ 0) (hf : ContDiffOn ℝ ∞ f d.fluxes) :
    ContDiffOn ℝ ∞ (fun h => f (h / r ^ 2)) (scaled d m e r).fluxes :=
  hf.comp (contDiff_id.div_const _).contDiffOn (mapsTo_flux hr)

theorem original_X_scaled (he : e ≠ 0) (y : ℝ × ℝ × ℝ) :
    DiskScale.original ⟨m, e⟩ ((scaled d m e r).X y) = d.X (coord e r y) := by
  show e⁻¹ • e • d.X (coord e r y) = _
  rw [smul_smul, inv_mul_cancel₀ he, one_smul]

theorem field_X_scaled (he : e ≠ 0) (y : ℝ × ℝ × ℝ) :
    DiskScale.field ⟨m, e⟩ B ((scaled d m e r).X y) = m⁻¹ • B (d.X (coord e r y)) := by
  rw [DiskScale.field, original_X_scaled he]

theorem w_scaled (he : e ≠ 0) (h : ℝ) : (scaled d m e r).w h = d.w (h / r ^ 2) := by
  show e * d.g * (d.omega (h / r ^ 2) / e) = d.g * d.omega (h / r ^ 2)
  field_simp

/-- **The scaled raw disk is a normalized disk** of the scaled equilibrium. -/
theorem isBoozerDisk_scaled (hE : IsEquilibrium U B p) (h : IsRawDisk U B p κ d)
    (hm : 0 < m) (hm0 : d.b 0 = m) (he : 0 < e) (hr : 0 < r) (hrel : m = e ^ 2 / r ^ 2)
    (hκ : κ = r * m) :
    IsBoozerDisk (DiskScale.dilate ⟨m, e⟩ '' U) (DiskScale.field ⟨m, e⟩ B)
      (DiskScale.pressure ⟨m, e⟩ p) (scaled d m e r) where
  equilibrium := isEquilibrium_scale hm he hE
  flux_pos := mul_pos (by positivity) h.flux_pos
  g_pos := mul_pos he h.g_pos
  smooth := (h.smooth.comp (coord e r).contDiff.contDiffOn (mapsTo_coord hr.ne')).const_smul e
  image := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨d.X (coord e r y), h.image ⟨_, (mem_domain_scaled hr.ne' y).1 hy, rfl⟩, rfl⟩
  fibers y hy y' hy' := by
    show e • d.X (coord e r y) = e • d.X (coord e r y') ↔ _
    rw [(smul_right_injective E3 he.ne').eq_iff,
      h.fibers _ ((mem_domain_scaled hr.ne' y).1 hy) _ ((mem_domain_scaled hr.ne' y').1 hy'),
      period_scaled]
    simp only [coord_apply]
    constructor
    · rintro ⟨h2, k, hk⟩
      refine ⟨smul_right_injective _ (inv_ne_zero hr.ne') h2, k, ?_⟩
      have : y.1 - y'.1 = e * (e⁻¹ * y.1 - e⁻¹ * y'.1) := by field_simp
      rw [this, hk]
      ring
    · rintro ⟨h2, k, hk⟩
      refine ⟨by rw [h2], k, ?_⟩
      rw [← mul_sub, hk]
      field_simp
  positive y hy := by
    rw [S_scaled he.ne' hr.ne']
    exact mul_pos (by positivity) (h.positive _ ((mem_domain_scaled hr.ne' y).1 hy))
  closed_axis := by
    rw [axis_scaled, period_scaled]
    have h1 := isClosedCurve_smul he.ne' (isClosedCurve_comp_mul (inv_pos.2 he) h.closed_axis)
    rwa [div_inv_eq_mul, mul_comm] at h1
  smooth_axis := by
    rw [axis_scaled]
    exact (h.smooth_axis.comp (contDiff_const.mul contDiff_id)).const_smul e
  unit_speed l := by
    rw [deriv_axis_scaled he.ne']
    exact h.unit_speed _
  curvature_pos l := by
    show 0 < ‖deriv (deriv (scaled d m e r).axis) l‖
    rw [deriv_deriv_axis_scaled he.ne', norm_smul]
    exact mul_pos (by simpa using he.ne') (h.curvature_pos _)
  smooth_strength :=
    (h.smooth_strength.comp
      (contDiff_const_smul (r⁻¹ : ℝ) : ContDiff ℝ ∞ fun z : ℝ × ℝ => r⁻¹ • z).contDiffOn
      (fun z hz => (mem_disk_scaled hr.ne' z).1 hz)).div_const m
  strength_pos z hz := div_pos (h.strength_pos _ ((mem_disk_scaled hr.ne' z).1 hz)) hm
  axial_strength := by
    show d.b (r⁻¹ • (0 : ℝ × ℝ)) / m = 1
    rw [smul_zero, hm0, div_self hm.ne']
  linear_strength z := by
    have hfun : (scaled d m e r).b = m⁻¹ • fun z => d.b (r⁻¹ • z) := by
      funext z
      show d.b (r⁻¹ • z) / m = m⁻¹ * d.b (r⁻¹ • z)
      rw [div_eq_inv_mul]
    rw [hfun, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul d.b (inv_ne_zero hr.ne'),
      smul_zero]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h.linear_strength]
    rw [hκ]
    field_simp
  smooth_radial :=
    (h.smooth_radial.comp (coord e r).contDiff.contDiffOn (mapsTo_coord hr.ne')).div_const e
  periodic z hz l := by
    have hp := h.periodic _ ((mem_disk_scaled hr.ne' z).1 hz) (e⁻¹ * l)
    simp only at hp
    show d.β (coord e r (l + (scaled d m e r).period, z)) / e = d.β (coord e r (l, z)) / e
    rw [period_scaled, coord_apply, coord_apply]
    simp only
    rw [show e⁻¹ * (l + e * d.period) = e⁻¹ * l + d.period by field_simp, hp]
  smooth_G := (contDiffOn_flux hr.ne' h.smooth_G).div_const m
  smooth_I := (contDiffOn_const.mul (contDiffOn_flux hr.ne' h.smooth_I)).div_const e
  smooth_J := (contDiffOn_flux hr.ne' h.smooth_J).div_const e
  smooth_speed := (contDiffOn_flux hr.ne' h.smooth_speed).div_const e
  smooth_pressure := (contDiffOn_flux hr.ne' h.smooth_pressure).div_const _
  longitudinal_unit := by
    show d.G (0 / r ^ 2) / m = 1
    rw [zero_div, axial_G h, hm0, div_self hm.ne']
  angular_zero := by
    show r ^ 2 * d.I (0 / r ^ 2) / e = 0
    rw [zero_div, h.angular_factor 0 ⟨le_rfl, h.flux_pos⟩]
    simp
  angular_factor hh hmem := by
    show r ^ 2 * d.I (hh / r ^ 2) / e = 2 * hh * (d.J (hh / r ^ 2) / e)
    rw [h.angular_factor _ ((mem_fluxes_scaled hr.ne' hh).1 hmem)]
    field_simp
  transverse hh hmem := by
    rw [w_scaled he.ne']
    exact h.transverse _ ((mem_fluxes_scaled hr.ne' hh).1 hmem)
  n_ne_zero := by
    show d.omega (0 / r ^ 2) / e ≠ 0
    rw [zero_div]
    have h0 := h.transverse 0 ⟨le_rfl, h.flux_pos⟩
    exact div_ne_zero (right_ne_zero_of_mul h0) he.ne'
  strength y hy := by
    rw [field_X_scaled he.ne', norm_smul, h.strength _ ((mem_domain_scaled hr.ne' y).1 hy),
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm)]
    show m⁻¹ * d.b (r⁻¹ • y.2) = d.b (r⁻¹ • y.2) / m
    rw [div_eq_inv_mul]
  pressure y hy := by
    show p (DiskScale.original ⟨m, e⟩ ((scaled d m e r).X y)) / m ^ 2 =
      d.pPhys (ψ y.2 / r ^ 2) / m ^ 2
    rw [original_X_scaled he.ne', h.pressure _ ((mem_domain_scaled hr.ne' y).1 hy),
      psi_coord hr.ne']
  contravariant y hy := by
    rw [field_X_scaled he.ne', S_scaled he.ne' hr.ne', W_scaled he.ne' hr.ne',
      h.contravariant _ ((mem_domain_scaled hr.ne' y).1 hy), smul_smul]
    congr 1
    subst hrel
    field_simp
  jacobian y hy := by
    have hy0 := (mem_domain_scaled hr.ne' y).1 hy
    have hb := h.strength_pos _ hy0.2
    show (scaled d m e r).S y = (d.G (ψ y.2 / r ^ 2) / m + d.omega (ψ y.2 / r ^ 2) / e *
      (r ^ 2 * d.I (ψ y.2 / r ^ 2) / e)) / (d.b (r⁻¹ • y.2) / m) ^ 2
    rw [S_scaled he.ne' hr.ne', h.jacobian _ hy0]
    simp only [psi_coord hr.ne']
    change (e * r⁻¹) ^ 2 * ((d.G (ψ y.2 / r ^ 2) + d.omega (ψ y.2 / r ^ 2) *
      d.I (ψ y.2 / r ^ 2)) / d.b (r⁻¹ • y.2) ^ 2) = _
    subst hrel
    field_simp
  longitudinal y hy := by
    rw [field_X_scaled he.ne', Xl_scaled he.ne' hr.ne', real_inner_smul_left,
      h.longitudinal _ ((mem_domain_scaled hr.ne' y).1 hy), psi_coord hr.ne']
    exact inv_mul_eq_div _ _
  covariant_u y hy := by
    rw [field_X_scaled he.ne', Xu_scaled he.ne' hr.ne', real_inner_smul_left,
      real_inner_smul_right, h.covariant_u _ ((mem_domain_scaled hr.ne' y).1 hy),
      psi_coord hr.ne']
    show m⁻¹ * (e * r⁻¹ * ((r⁻¹ * y.2.1) * d.β (coord e r y) -
      (r⁻¹ * y.2.2) * d.J (ψ y.2 / r ^ 2))) =
      y.2.1 * (d.β (coord e r y) / e) - y.2.2 * (d.J (ψ y.2 / r ^ 2) / e)
    subst hrel
    field_simp
  covariant_v y hy := by
    rw [field_X_scaled he.ne', Xv_scaled he.ne' hr.ne', real_inner_smul_left,
      real_inner_smul_right, h.covariant_v _ ((mem_domain_scaled hr.ne' y).1 hy),
      psi_coord hr.ne']
    show m⁻¹ * (e * r⁻¹ * ((r⁻¹ * y.2.2) * d.β (coord e r y) +
      (r⁻¹ * y.2.1) * d.J (ψ y.2 / r ^ 2))) =
      y.2.2 * (d.β (coord e r y) / e) + y.2.1 * (d.J (ψ y.2 / r ^ 2) / e)
    subst hrel
    field_simp

end QS.DefiniteDisk
