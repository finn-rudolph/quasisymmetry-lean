module

public import QS.Defs.DiskScaling
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.ConstMulAction

/-! The equilibrium in new units (statements/DefiniteBoozerDisk.md, `DiskScale`).

For `m, e > 0` and the scale `c = ⟨m, e⟩`, the field `B'(y) = B(y/e)/m` with pressure
`p'(y) = p(y/e)/m²` is an equilibrium on `e·U` (`isEquilibrium_scale`): derivatives in `y`
carry a factor `1/e`, so `curl B' × B' = (curl B × B)/(e m²) = ∇p/(e m²) = ∇p'`. -/

@[expose] public section

namespace QS.DefiniteDisk

open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Multiplication by a nonzero real as a continuous linear equivalence. -/
noncomputable def smulEquiv (a : ℝ) (ha : a ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (a • ContinuousLinearMap.id ℝ E)
    (a⁻¹ • ContinuousLinearMap.id ℝ E)
    (fun y => by
      change a⁻¹ • a • y = y
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul])
    (fun y => by
      change a • a⁻¹ • y = y
      rw [smul_smul, mul_inv_cancel₀ ha, one_smul])

theorem smulEquiv_apply (a : ℝ) (ha : a ≠ 0) (y : E) : smulEquiv a ha y = a • y := rfl

/-- The chain rule for a dilation of the variable, without differentiability. -/
theorem fderiv_comp_smul (f : E → F) {a : ℝ} (ha : a ≠ 0) (x : E) :
    fderiv ℝ (fun y => f (a • y)) x = a • fderiv ℝ f (a • x) := by
  have h : (fun y => f (a • y)) = f ∘ (smulEquiv a ha : E → E) := rfl
  rw [h, ContinuousLinearEquiv.comp_right_fderiv]
  ext v
  simp [smulEquiv_apply]

theorem fderiv_scale_apply (f : E → F) (m : ℝ) {a : ℝ} (ha : a ≠ 0) (x v : E) :
    fderiv ℝ (fun y => m • f (a • y)) x v = (m * a) • fderiv ℝ f (a • x) v := by
  have h : (fun y => m • f (a • y)) = m • fun y => f (a • y) := rfl
  rw [h, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul f ha]
  simp [smul_smul]

variable {m e : ℝ}

theorem field_eq (B : E3 → E3) : DiskScale.field ⟨m, e⟩ B = fun y => m⁻¹ • B (e⁻¹ • y) := rfl

theorem partialDeriv_scale (B : E3 → E3) (he : e ≠ 0) (y : E3) (j i : Fin 3) :
    partialDeriv (DiskScale.field ⟨m, e⟩ B) y j i =
      m⁻¹ * e⁻¹ * partialDeriv B (e⁻¹ • y) j i := by
  rw [partialDeriv, partialDeriv, field_eq, fderiv_scale_apply B m⁻¹ (inv_ne_zero he)]
  simp [smul_eq_mul, mul_assoc]

theorem curl_scale (B : E3 → E3) (he : e ≠ 0) (y : E3) :
    curl (DiskScale.field ⟨m, e⟩ B) y = (m⁻¹ * e⁻¹) • curl B (e⁻¹ • y) := by
  refine E3.ext3 ?_ ?_ ?_ <;>
    simp only [curl_apply_zero, curl_apply_one, curl_apply_two, PiLp.smul_apply, smul_eq_mul,
      partialDeriv_scale B he] <;> ring

theorem divergence_scale (B : E3 → E3) (he : e ≠ 0) (y : E3) :
    divergence (DiskScale.field ⟨m, e⟩ B) y = m⁻¹ * e⁻¹ * divergence B (e⁻¹ • y) := by
  simp only [divergence, partialDeriv_scale B he, ← Finset.mul_sum]

theorem pressure_eq (p : E3 → ℝ) :
    DiskScale.pressure ⟨m, e⟩ p = (m ^ 2)⁻¹ • fun y => p (e⁻¹ • y) := by
  funext y
  simp [DiskScale.pressure, DiskScale.original, div_eq_inv_mul]

theorem gradient_scale (p : E3 → ℝ) (he : e ≠ 0) (y : E3) :
    gradient (DiskScale.pressure ⟨m, e⟩ p) y = ((m ^ 2)⁻¹ * e⁻¹) • gradient p (e⁻¹ • y) := by
  rw [gradient, gradient, pressure_eq, fderiv_const_smul_field, Pi.smul_apply,
    fderiv_comp_smul p (inv_ne_zero he), smul_smul, map_smul]

theorem mem_dilate_iff {U : Set E3} (he : e ≠ 0) (y : E3) :
    y ∈ DiskScale.dilate ⟨m, e⟩ '' U ↔ e⁻¹ • y ∈ U := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [DiskScale.dilate, smul_smul, inv_mul_cancel₀ he] using hx
  · intro h
    exact ⟨e⁻¹ • y, h, by simp [DiskScale.dilate, smul_smul, mul_inv_cancel₀ he]⟩

theorem dilate_image_eq (U : Set E3) (he : e ≠ 0) :
    DiskScale.dilate ⟨m, e⟩ '' U = (fun y : E3 => e⁻¹ • y) ⁻¹' U := by
  ext y
  exact mem_dilate_iff he y

/-- **The equilibrium in new units.** -/
theorem isEquilibrium_scale {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} (hm : 0 < m) (he : 0 < e)
    (h : IsEquilibrium U B p) :
    IsEquilibrium (DiskScale.dilate ⟨m, e⟩ '' U) (DiskScale.field ⟨m, e⟩ B)
      (DiskScale.pressure ⟨m, e⟩ p) where
  isOpen := by
    rw [dilate_image_eq U he.ne']
    exact h.isOpen.preimage
      (continuous_const_smul (e⁻¹ : ℝ) : Continuous fun y : E3 => e⁻¹ • y)
  field_smooth := by
    rw [field_eq]
    refine ContDiffOn.const_smul m⁻¹ ?_
    refine h.field_smooth.comp
      (contDiff_const_smul (e⁻¹ : ℝ) : ContDiff ℝ ∞ fun y : E3 => e⁻¹ • y).contDiffOn ?_
    intro y hy
    exact (mem_dilate_iff he.ne' y).1 hy
  pressure_smooth := by
    rw [pressure_eq]
    refine ContDiffOn.const_smul ((m ^ 2)⁻¹ : ℝ) ?_
    refine h.pressure_smooth.comp
      (contDiff_const_smul (e⁻¹ : ℝ) : ContDiff ℝ ∞ fun y : E3 => e⁻¹ • y).contDiffOn ?_
    intro y hy
    exact (mem_dilate_iff he.ne' y).1 hy
  nonzero y hy := by
    rw [field_eq]
    exact smul_ne_zero (inv_ne_zero hm.ne') (h.nonzero _ ((mem_dilate_iff he.ne' y).1 hy))
  solenoidal y hy := by
    rw [divergence_scale B he.ne', h.solenoidal _ ((mem_dilate_iff he.ne' y).1 hy), mul_zero]
  balance y hy := by
    have hx := (mem_dilate_iff he.ne' y).1 hy
    rw [curl_scale B he.ne', gradient_scale p he.ne', ← h.balance _ hx]
    show cross _ (m⁻¹ • B (e⁻¹ • y)) = _
    rw [cross_smul_left, cross_smul_right, smul_smul]
    congr 1
    ring

end QS.DefiniteDisk
