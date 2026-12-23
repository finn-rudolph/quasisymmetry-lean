module

public import QS.Proofs.ZeroMomentExampleBalance
public import QS.Defs.PhysicalMoments
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.FillingExampleResonant
import QS.Proofs.RotationExampleAction
import QS.Proofs.RotationExampleFillings
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The parallel current `λ` of the signed witness field and its derivatives on `Γ`.

On the domain of the label, `λ = 16 ε v / F` with `F = |B|²` (from `curl B = 16 ε v K` and
`B · K = 1`). On `Γ`: `λ = 0`, `dλ = 0`, `V = T × D_T T = e_z`, and
`d(Vλ)(w) = 16 ε D²v(w, e_z) = 32 ε w₂`. -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample RotationExample Real
open scoped ContDiff

namespace IsSignedLabel

variable {W : Set E3} {v : E3 → ℝ} (h : IsSignedLabel W v)
include h

theorem strength_pos (ε : ℝ) {x : E3} (hx : x ∈ W) : 0 < strengthSq (rankOneField (prim ε v)) x := by
  unfold strengthSq
  exact pow_pos (norm_pos_iff.2 (h.field_ne_zero ε hx)) 2

theorem strength_smooth (ε : ℝ) : ContDiffOn ℝ ∞ (strengthSq (rankOneField (prim ε v))) W :=
  (h.field_smooth ε).norm_sq ℝ

/-- `1/F`. -/
theorem invStrength_smooth (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun y => (strengthSq (rankOneField (prim ε v)) y)⁻¹) W :=
  (h.strength_smooth ε).inv fun y hy => (h.strength_pos ε hy).ne'

theorem strength_on_Γ (ε : ℝ) {x : E3} (hx : x ∈ Γ) :
    strengthSq (rankOneField (prim ε v)) x = 1 := by
  unfold strengthSq
  rw [h.field_on_Γ ε hx, norm_sq_eq3, cross_north_apply]
  have : q x = 1 := hx.1
  simp only [q] at this
  simp; linarith

theorem current_eq (ε : ℝ) {x : E3} (hx : x ∈ W) :
    parallelCurrentCoeff (rankOneField (prim ε v)) x =
      16 * ε * v x * (strengthSq (rankOneField (prim ε v)) x)⁻¹ := by
  unfold parallelCurrentCoeff
  rw [h.curl_field ε hx, inner_smul_left, real_inner_comm, h.pairing ε hx]
  simp only [conj_trivial, mul_one]
  rw [div_eq_mul_inv]

theorem current_eventually (ε : ℝ) {x : E3} (hx : x ∈ W) :
    parallelCurrentCoeff (rankOneField (prim ε v)) =ᶠ[nhds x]
      fun y => 16 * ε * v y * (strengthSq (rankOneField (prim ε v)) y)⁻¹ :=
  Filter.eventually_of_mem (h.isOpen.mem_nhds hx) fun y hy => h.current_eq ε hy

theorem current_on_Γ (ε : ℝ) {x : E3} (hx : x ∈ Γ) :
    parallelCurrentCoeff (rankOneField (prim ε v)) x = 0 := by
  rw [h.current_eq ε (h.axis hx), h.value x hx]; ring

theorem hasFDerivAt_invStrength (ε : ℝ) {x : E3} (hx : x ∈ W) :
    HasFDerivAt (fun y => (strengthSq (rankOneField (prim ε v)) y)⁻¹)
      (fderiv ℝ (fun y => (strengthSq (rankOneField (prim ε v)) y)⁻¹) x) x :=
  (((h.invStrength_smooth ε).contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt

/-- The derivative of `λ` on the domain. -/
theorem fderiv_current (ε : ℝ) {y : E3} (hy : y ∈ W) :
    fderiv ℝ (parallelCurrentCoeff (rankOneField (prim ε v))) y =
      (16 * ε * v y) • fderiv ℝ (fun y => (strengthSq (rankOneField (prim ε v)) y)⁻¹) y +
        (strengthSq (rankOneField (prim ε v)) y)⁻¹ • ((16 * ε) • fderiv ℝ v y) := by
  rw [(h.current_eventually ε hy).fderiv_eq]
  exact (((h.differentiableAt hy).hasFDerivAt.const_mul (16 * ε)).mul
    (h.hasFDerivAt_invStrength ε hy)).fderiv

theorem fderiv_current_on_Γ (ε : ℝ) {x : E3} (hx : x ∈ Γ) :
    fderiv ℝ (parallelCurrentCoeff (rankOneField (prim ε v))) x = 0 := by
  rw [h.fderiv_current ε (h.axis hx), h.value x hx, h.critical x hx]
  simp

/-! ### The binormal field `V` -/

theorem tangent_smooth (ε : ℝ) : ContDiffOn ℝ ∞ (fieldTangent (rankOneField (prim ε v))) W :=
  (((h.field_smooth ε).norm ℝ fun y hy => h.field_ne_zero ε hy).inv fun y hy =>
    norm_ne_zero_iff.2 (h.field_ne_zero ε hy)).smul (h.field_smooth ε)

theorem curvature_smooth (ε : ℝ) : ContDiffOn ℝ ∞ (fieldCurvature (rankOneField (prim ε v))) W :=
  ((h.tangent_smooth ε).fderiv_of_isOpen h.isOpen (by simp)).clm_apply (h.tangent_smooth ε)

theorem V_smooth (ε : ℝ) : ContDiffOn ℝ ∞ (Moments.V (rankOneField (prim ε v))) W :=
  contDiffOn_cross (h.tangent_smooth ε) (h.curvature_smooth ε)

theorem V_on_Γ (ε : ℝ) {x : E3} (hx : x ∈ Γ) : Moments.V (rankOneField (prim ε v)) x = north := by
  have hB : DifferentiableAt ℝ (rankOneField (prim ε v)) x :=
    ((h.field_smooth ε).contDiffAt (h.isOpen.mem_nhds (h.axis hx))).differentiableAt (by simp)
  have hax := axial_of_equivariant hB (h.field_rot ε (h.axis hx)) (h.field_on_Γ ε hx) hx.1 hx.2
  have hT : fieldTangent (rankOneField (prim ε v)) x = cross north x := by
    have hn : ‖rankOneField (prim ε v) x‖ = 1 := by
      have := h.strength_on_Γ ε hx
      unfold strengthSq at this
      nlinarith [norm_nonneg (rankOneField (prim ε v) x)]
    rw [fieldTangent, hn, inv_one, one_smul, h.field_on_Γ ε hx]
  rw [Moments.V, hT, hax.2.2, cross_north_apply]
  have hq : x 0 ^ 2 + x 1 ^ 2 = 1 := hx.1
  apply ext3 <;> simp [cross_apply0, cross_apply1, cross_apply2, north, hx.2] <;> linarith

/-- `d(Vλ)` on `Γ`. -/
theorem fderiv_Vlambda_on_Γ (ε : ℝ) {x : E3} (hx : x ∈ Γ) (w : E3) :
    fderiv ℝ (Moments.Vlambda (rankOneField (prim ε v))) x w = 32 * ε * w 2 := by
  set B := rankOneField (prim ε v)
  set G : E3 → ℝ := fun y => (strengthSq B y)⁻¹
  have hxW := h.axis hx
  have hWn := h.isOpen.mem_nhds hxW
  have hGs : ContDiffOn ℝ ∞ G W := h.invStrength_smooth ε
  have hVd : DifferentiableAt ℝ (Moments.V B) x :=
    ((h.V_smooth ε).contDiffAt hWn).differentiableAt (by simp)
  have hDv : DifferentiableAt ℝ (fderiv ℝ v) x :=
    ((h.smooth.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).contDiffAt hWn).differentiableAt
      (by simp)
  have hDG : DifferentiableAt ℝ (fderiv ℝ G) x :=
    ((hGs.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).contDiffAt hWn).differentiableAt (by simp)
  -- `Vλ = 16 ε (v · a₁ + G · a₂)` near `x`
  have heq : Moments.Vlambda B =ᶠ[nhds x] fun y =>
      16 * ε * v y * fderiv ℝ G y (Moments.V B y) +
        G y * (16 * ε * fderiv ℝ v y (Moments.V B y)) := by
    refine Filter.eventually_of_mem hWn fun y hy => ?_
    show fderiv ℝ (parallelCurrentCoeff B) y (Moments.V B y) = _
    rw [h.fderiv_current ε hy]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rfl
  have ha₁ : HasFDerivAt (fun y => fderiv ℝ G y (Moments.V B y))
      ((fderiv ℝ G x).comp (fderiv ℝ (Moments.V B) x) +
        (fderiv ℝ (fderiv ℝ G) x).flip (Moments.V B x)) x :=
    hDG.hasFDerivAt.clm_apply hVd.hasFDerivAt
  have ha₂ : HasFDerivAt (fun y => fderiv ℝ v y (Moments.V B y))
      ((fderiv ℝ v x).comp (fderiv ℝ (Moments.V B) x) +
        (fderiv ℝ (fderiv ℝ v) x).flip (Moments.V B x)) x :=
    hDv.hasFDerivAt.clm_apply hVd.hasFDerivAt
  have hv := (h.differentiableAt hxW).hasFDerivAt
  have hG := h.hasFDerivAt_invStrength ε hxW
  have hall : HasFDerivAt (fun y => 16 * ε * v y * fderiv ℝ G y (Moments.V B y) +
      G y * (16 * ε * fderiv ℝ v y (Moments.V B y))) _ x :=
    ((hv.const_mul (16 * ε)).mul ha₁).add (hG.mul (ha₂.const_mul (16 * ε)))
  rw [heq.fderiv_eq, hall.fderiv]
  simp only [B, G]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, h.value x hx, h.critical x hx,
    h.strength_on_Γ ε hx, inv_one, ContinuousLinearMap.zero_apply, zero_add, mul_zero,
    zero_mul, h.V_on_Γ ε hx, h.hessian x hx w north, add_zero, one_mul]
  simp only [inner_eq3, north]
  simp [hx.2]
  ring

end IsSignedLabel

end QS.ZeroMomentExample
