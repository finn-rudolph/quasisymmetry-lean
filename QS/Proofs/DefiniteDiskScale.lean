module

public import QS.Proofs.DefiniteDiskRaw
public import QS.Proofs.DefiniteDiskEquilibrium
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-! From the raw disk to the normalized disk of `DefiniteBoozerDisk`
(statements/DefiniteBoozerDisk.md).

Let `d` be a raw disk (`IsRawDisk`) with center strength `m = b(0) > 0` and strength gradient
`κ du`, `κ > 0`. With the length unit `e` and the flux factor `r`, related by `r² m = e²` and
`r m = κ`, `scaled d m e r` has position `X'(l, z) = e X(l/e, z/r)`. In the field `B/m` the flux
through the dilated meridian is `e²/m` times the old one, which is `r²` times: so `ψ' = r² ψ`,
`z' = r z`. Then `X'_l = X_l`, `X'_u = (e/r) X_u`, `S' = (e/r)² S = m S`, `W' = W`, `ω' = ω/e`,
`w' = w`, `G' = G/m`, `β' = β/e`, `J' = J/e`, `I' = r² I/e`, `b' = b/m`, `p' = p/m²`, `g' = e g`.
`isBoozerDisk_scaled` and `coversCore_scaled` verify every clause of `DefiniteBoozerDisk` for it.

On the axis `B = W/S = X_l/S` with `|X_l| = 1`, which gives `G(0) = b(0)` (`axial_G`),
`b(0)² = F₀` (`axial_strength_sq`) and `g = A₀/b(0)` (`speed_eq`). -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk
open scoped ContDiff

/-! ### Coordinates -/

/-- Raw coordinates `(l/e, z/r)` of the scaled point `(l, z)`. -/
noncomputable def coord (e r : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (e⁻¹ • ContinuousLinearMap.id ℝ ℝ).prodMap (r⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))

theorem coord_apply (e r : ℝ) (y : ℝ × ℝ × ℝ) : coord e r y = (e⁻¹ * y.1, r⁻¹ • y.2) := rfl

noncomputable def coordEquiv (e r : ℝ) (he : e ≠ 0) (hr : r ≠ 0) :
    (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (coord e r) (coord e⁻¹ r⁻¹)
    (fun y => by
      rw [coord_apply, coord_apply, inv_inv, inv_inv, smul_smul, mul_inv_cancel₀ hr, one_smul,
        ← mul_assoc, mul_inv_cancel₀ he, one_mul])
    (fun y => by
      rw [coord_apply, coord_apply, inv_inv, inv_inv, smul_smul, inv_mul_cancel₀ hr, one_smul,
        ← mul_assoc, inv_mul_cancel₀ he, one_mul])

theorem psi_smul (c : ℝ) (z : ℝ × ℝ) : ψ (c • z) = c ^ 2 * ψ z := by
  simp only [ψ, q, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem psi_inv_smul (r : ℝ) (z : ℝ × ℝ) : ψ (r⁻¹ • z) = ψ z / r ^ 2 := by
  rw [psi_smul, inv_pow, inv_mul_eq_div]

/-- The normalized disk built from a raw one. -/
noncomputable def scaled (d : BoozerDisk) (m e r : ℝ) : BoozerDisk where
  δ := r ^ 2 * d.δ
  g := e * d.g
  X := fun y => e • d.X (coord e r y)
  b := fun z => d.b (r⁻¹ • z) / m
  β := fun y => d.β (coord e r y) / e
  G := fun h => d.G (h / r ^ 2) / m
  I := fun h => r ^ 2 * d.I (h / r ^ 2) / e
  J := fun h => d.J (h / r ^ 2) / e
  omega := fun h => d.omega (h / r ^ 2) / e
  pPhys := fun h => d.pPhys (h / r ^ 2) / m ^ 2

variable {d : BoozerDisk} {m e r κ : ℝ}

theorem isOpen_disk (d : BoozerDisk) : IsOpen d.disk :=
  isOpen_lt (by unfold ψ q; fun_prop) continuous_const

theorem isOpen_domain (d : BoozerDisk) : IsOpen d.domain := isOpen_univ.prod (isOpen_disk d)

theorem zero_mem_disk (hδ : 0 < d.δ) : (0 : ℝ × ℝ) ∈ d.disk := by
  show ψ 0 < d.δ
  simpa [ψ, q] using hδ

theorem axis_mem_domain (hδ : 0 < d.δ) (l : ℝ) : ((l, 0) : ℝ × ℝ × ℝ) ∈ d.domain :=
  ⟨Set.mem_univ _, zero_mem_disk hδ⟩

theorem mem_disk_scaled (hr : r ≠ 0) (z : ℝ × ℝ) :
    z ∈ (scaled d m e r).disk ↔ r⁻¹ • z ∈ d.disk := by
  show ψ z < r ^ 2 * d.δ ↔ ψ (r⁻¹ • z) < d.δ
  rw [psi_inv_smul r, div_lt_iff₀ (by positivity), mul_comm]

theorem mem_domain_scaled (hr : r ≠ 0) (y : ℝ × ℝ × ℝ) :
    y ∈ (scaled d m e r).domain ↔ coord e r y ∈ d.domain := by
  simp only [domain, Set.mem_prod, Set.mem_univ, true_and]
  rw [mem_disk_scaled hr]
  rfl

theorem mem_fluxes_scaled (hr : r ≠ 0) (h : ℝ) :
    h ∈ (scaled d m e r).fluxes ↔ h / r ^ 2 ∈ d.fluxes := by
  have hr2 : 0 < r ^ 2 := by positivity
  show h ∈ Set.Ico 0 (r ^ 2 * d.δ) ↔ h / r ^ 2 ∈ Set.Ico 0 d.δ
  simp only [Set.mem_Ico]
  rw [div_lt_iff₀ hr2, le_div_iff₀ hr2, zero_mul, mul_comm d.δ]

theorem psi_coord (_hr : r ≠ 0) (y : ℝ × ℝ × ℝ) : ψ (coord e r y).2 = ψ y.2 / r ^ 2 :=
  psi_inv_smul r y.2

/-! ### Derivatives of the scaled position -/

theorem fderiv_X_scaled (he : e ≠ 0) (hr : r ≠ 0) (y v : ℝ × ℝ × ℝ) :
    fderiv ℝ (scaled d m e r).X y v = e • fderiv ℝ d.X (coord e r y) (coord e r v) := by
  have h : (scaled d m e r).X = e • (d.X ∘ (coordEquiv e r he hr : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ))) :=
    rfl
  rw [h, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

theorem Xl_scaled (he : e ≠ 0) (hr : r ≠ 0) (y : ℝ × ℝ × ℝ) :
    (scaled d m e r).Xl y = d.Xl (coord e r y) := by
  rw [Xl, fderiv_X_scaled he hr, Xl]
  have : coord e r ((1, 0, 0) : ℝ × ℝ × ℝ) = e⁻¹ • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
    simp [coord_apply]
  rw [this, map_smul, smul_smul, mul_inv_cancel₀ he, one_smul]

theorem Xu_scaled (he : e ≠ 0) (hr : r ≠ 0) (y : ℝ × ℝ × ℝ) :
    (scaled d m e r).Xu y = (e * r⁻¹) • d.Xu (coord e r y) := by
  rw [Xu, fderiv_X_scaled he hr, Xu]
  have : coord e r ((0, 1, 0) : ℝ × ℝ × ℝ) = r⁻¹ • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    simp [coord_apply]
  rw [this, map_smul, smul_smul]

theorem Xv_scaled (he : e ≠ 0) (hr : r ≠ 0) (y : ℝ × ℝ × ℝ) :
    (scaled d m e r).Xv y = (e * r⁻¹) • d.Xv (coord e r y) := by
  rw [Xv, fderiv_X_scaled he hr, Xv]
  have : coord e r ((0, 0, 1) : ℝ × ℝ × ℝ) = r⁻¹ • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp [coord_apply]
  rw [this, map_smul, smul_smul]

theorem S_scaled (he : e ≠ 0) (hr : r ≠ 0) (y : ℝ × ℝ × ℝ) :
    (scaled d m e r).S y = (e * r⁻¹) ^ 2 * d.S (coord e r y) := by
  rw [S, Xu_scaled he hr, Xv_scaled he hr, Xl_scaled he hr, S, cross_smul_left,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem W_scaled (he : e ≠ 0) (hr : r ≠ 0) (y : ℝ × ℝ × ℝ) :
    (scaled d m e r).W y = d.W (coord e r y) := by
  rw [W, W, Xl_scaled he hr, Xu_scaled he hr, Xv_scaled he hr, psi_coord hr]
  congr 1
  show (d.omega (ψ y.2 / r ^ 2) / e) • (y.2.1 • (e * r⁻¹) • d.Xv (coord e r y) -
      y.2.2 • (e * r⁻¹) • d.Xu (coord e r y)) =
    d.omega (ψ y.2 / r ^ 2) • ((r⁻¹ * y.2.1) • d.Xv (coord e r y) -
      (r⁻¹ * y.2.2) • d.Xu (coord e r y))
  simp only [smul_sub, smul_smul]
  congr 2 <;> field_simp

/-! ### The axis -/

theorem axis_scaled (d : BoozerDisk) (m e r : ℝ) :
    (scaled d m e r).axis = fun l => e • d.axis (e⁻¹ * l) := by
  funext l
  simp [axis, scaled, coord_apply]

theorem hasDerivAt_axis {d : BoozerDisk} (hX : ContDiffOn ℝ ∞ d.X d.domain) (hδ : 0 < d.δ)
    (l : ℝ) : HasDerivAt d.axis (d.Xl (l, 0)) l := by
  have hd : DifferentiableAt ℝ d.X (l, 0) :=
    (hX.differentiableOn (by simp)).differentiableAt
      ((isOpen_domain d).mem_nhds (axis_mem_domain hδ l))
  have hc : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ × ℝ)) ((1, 0) : ℝ × ℝ × ℝ) l :=
    (hasDerivAt_id' l).prodMk (hasDerivAt_const l (0 : ℝ × ℝ))
  exact hd.hasFDerivAt.comp_hasDerivAt l hc

theorem deriv_axis_scaled (he : e ≠ 0) (d : BoozerDisk) (l : ℝ) :
    deriv (scaled d m e r).axis l = deriv d.axis (e⁻¹ * l) := by
  rw [axis_scaled]
  have h : (fun l => e • d.axis (e⁻¹ * l)) = e • fun l => d.axis (e⁻¹ * l) := rfl
  rw [h, deriv_const_smul_field, deriv_comp_mul_left, smul_smul, mul_inv_cancel₀ he, one_smul]

theorem deriv_deriv_axis_scaled (he : e ≠ 0) (d : BoozerDisk) (l : ℝ) :
    deriv (deriv (scaled d m e r).axis) l = e⁻¹ • deriv (deriv d.axis) (e⁻¹ * l) := by
  have h : deriv (scaled d m e r).axis = fun l => deriv d.axis (e⁻¹ * l) :=
    funext (deriv_axis_scaled he d)
  rw [h, deriv_comp_mul_left]

theorem isClosedCurve_smul {γ : ℝ → E3} {L : ℝ} (he : e ≠ 0) (h : IsClosedCurve γ L) :
    IsClosedCurve (e • γ) L where
  period_pos := h.period_pos
  periodic t := by
    show e • γ (t + L) = e • γ t
    rw [h.periodic t]
  contDiff := h.contDiff.const_smul e
  injOn s hs t ht hst := h.injOn hs ht (smul_right_injective E3 he hst)
  deriv_ne_zero t := by
    rw [deriv_const_smul_field]
    exact smul_ne_zero he (h.deriv_ne_zero t)

theorem isClosedCurve_comp_mul {γ : ℝ → E3} {L c : ℝ} (hc : 0 < c) (h : IsClosedCurve γ L) :
    IsClosedCurve (fun t => γ (c * t)) (L / c) where
  period_pos := div_pos h.period_pos hc
  periodic t := by
    show γ (c * (t + L / c)) = γ (c * t)
    have : c * (t + L / c) = c * t + L := by field_simp
    rw [this, h.periodic]
  contDiff := h.contDiff.comp (contDiff_const.mul contDiff_id)
  injOn s hs t ht hst := by
    have hmem : ∀ u ∈ Set.Ico 0 (L / c), c * u ∈ Set.Ico 0 L := fun u hu =>
      ⟨mul_nonneg hc.le hu.1, by
        have := hu.2
        rw [lt_div_iff₀ hc] at this
        linarith⟩
    exact mul_left_cancel₀ hc.ne' (h.injOn (hmem s hs) (hmem t ht) hst)
  deriv_ne_zero t := by
    rw [deriv_comp_mul_left]
    exact smul_ne_zero hc.ne' (h.deriv_ne_zero _)

theorem period_scaled (d : BoozerDisk) (m e r : ℝ) :
    (scaled d m e r).period = e * d.period := by
  simp only [period, scaled]
  ring

end QS.DefiniteDisk
