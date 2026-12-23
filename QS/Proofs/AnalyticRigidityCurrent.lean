module

public import QS.Proofs.AnalyticRigidityBracket
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The current is tangent to a surface with Boozer angles (step A3)

In a joint chart `X` of a flux surface the rows `⟨B, ∂_θ X⟩` and
`⟨B, ∂_φ X⟩` are constant. Differentiate each in the other direction and
subtract: the second derivatives of `X` cancel, and what remains is
`curl B · (∂_θ X × ∂_φ X) = 0`, that is `curl B · ∇s = 0` on the surface.
The chart is only assumed `C¹`. It is smooth because its derivative is a
smooth frame field evaluated along the chart.
-/

public section

namespace QS.Analytic

open JointBoozer
open FillingExample (ext3)
open scoped ContDiff

variable {B : E3 → E3} {s : E3 → ℝ}

/-! ### Smoothness of every joint chart -/

section Chart

variable {V : Set E3} {t : ℝ} {X : ℝ × ℝ → E3}

private theorem frameField_contDiffOn (hF : FrameHyp V B s) (n : ℕ) (β γ : ℝ) :
    ContDiffOn ℝ n (frameField B s β γ) V := fun x hx =>
  (JointBoozer.contDiffAt_frameField ((hF.contDiffAt_field hx).of_le (by exact_mod_cast le_top))
    ((hF.contDiffAt_label hx).of_le (by exact_mod_cast le_top)) (hF.nonzero x hx) β γ
    ).contDiffWithinAt

private theorem frameField_lin (B : E3 → E3) (s : E3 → ℝ) (x : E3) (bθ bφ cθ cφ a b : ℝ) :
    frameField B s (bθ * a + bφ * b) (cθ * a + cφ * b) x =
      a • frameField B s bθ cθ x + b • frameField B s bφ cφ x := by
  unfold frameField
  apply ext3 <;> simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> ring

/-- The derivative of a joint chart through the frame fields. -/
private theorem chart_fderiv_eq (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    {bθ bφ cθ cφ : ℝ} (h1 : HasBoozerCoefficients B s X (1, 0) bθ cθ)
    (h2 : HasBoozerCoefficients B s X (0, 1) bφ cφ) :
    fderiv ℝ X = fun u => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (frameField B s bθ cθ (X u)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (frameField B s bφ cφ (X u)) := by
  funext u
  refine ContinuousLinearMap.ext fun v => ?_
  rw [chart_fderiv hF hX h1 h2, frameField_lin]
  simp

/-- Every joint chart on a level of the regular region is smooth. -/
theorem chart_contDiff (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X) :
    ContDiff ℝ ∞ X := by
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hX.coefficients
  have mem : ∀ u, X u ∈ V := fun u => (chart_mem hX u).1
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 hX.contDiff.continuous
  | succ n ih =>
    have hd : ContDiff ℝ n (fderiv ℝ X) := by
      rw [chart_fderiv_eq hF hX h1 h2]
      exact (contDiff_const.smulRight ((frameField_contDiffOn hF n bθ cθ).comp_contDiff ih mem)).add
        (contDiff_const.smulRight ((frameField_contDiffOn hF n bφ cφ).comp_contDiff ih mem))
    push_cast
    rw [contDiff_succ_iff_fderiv]
    exact ⟨chart_differentiable hX, by simp, hd⟩

/-- The derivative of a constant Boozer row `u ↦ ⟨B (X u), ∂_v X u⟩` in the direction `w`. -/
private theorem row_deriv (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    {v : ℝ × ℝ} {b : ℝ} (hrow : ∀ u, inner ℝ (B (X u)) (fderiv ℝ X u v) = b) (u w : ℝ × ℝ) :
    inner ℝ (B (X u)) (fderiv ℝ (fderiv ℝ X) u w v) +
      inner ℝ (fderiv ℝ B (X u) (fderiv ℝ X u w)) (fderiv ℝ X u v) = 0 := by
  have hXs := chart_contDiff hF hX
  have hx : X u ∈ V := (chart_mem hX u).1
  have hBd : DifferentiableAt ℝ B (X u) := (hF.contDiffAt_field hx).differentiableAt (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ X) :=
    (hXs.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero
  have h1 : HasFDerivAt (fun y => B (X y)) ((fderiv ℝ B (X u)).comp (fderiv ℝ X u)) u :=
    hBd.hasFDerivAt.comp u ((chart_differentiable hX) u).hasFDerivAt
  have h2 : HasFDerivAt (fun y => fderiv ℝ X y v)
      ((fderiv ℝ X u).comp (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) + (fderiv ℝ (fderiv ℝ X) u).flip v) u :=
    (hdd u).hasFDerivAt.clm_apply (hasFDerivAt_const v u)
  have hg := h1.inner ℝ h2
  rw [show (fun y => inner ℝ (B (X y)) (fderiv ℝ X y v)) = fun _ => b from funext hrow] at hg
  have e := congrArg (fun L => L w) ((hasFDerivAt_const b u).unique hg)
  simp only [zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, add_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add] at e
  linarith

/-- In a joint chart, `curl B · ∇s = 0` at every point `X u`. -/
private theorem inner_curl_gradient_of_chart (hF : FrameHyp V B s)
    (hX : IsJointChart (leaf V s t) B s X) (u : ℝ × ℝ) :
    inner ℝ (curl B (X u)) (gradient s (X u)) = 0 := by
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hX.coefficients
  have hx : X u ∈ V := (chart_mem hX u).1
  have hXs := chart_contDiff hF hX
  have hsym : IsSymmSndFDerivAt ℝ X u :=
    hXs.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have eθ := row_deriv hF hX (v := ((0 : ℝ), (1 : ℝ))) (fun u => (h2 u).1) u ((1 : ℝ), (0 : ℝ))
  have eφ := row_deriv hF hX (v := ((1 : ℝ), (0 : ℝ))) (fun u => (h1 u).1) u ((0 : ℝ), (1 : ℝ))
  rw [hsym ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))] at eθ
  have hcurl := inner_sub_inner_eq_curl B (X u) (fderiv ℝ X u ((1 : ℝ), (0 : ℝ)))
    (fderiv ℝ X u ((0 : ℝ), (1 : ℝ)))
  have hcross : cross (fderiv ℝ X u ((1 : ℝ), (0 : ℝ))) (fderiv ℝ X u ((0 : ℝ), (1 : ℝ))) =
      ((bθ * cφ - bφ * cθ) / ‖B (X u)‖ ^ 2) • gradient s (X u) := by
    rw [chart_fderiv hF hX h1 h2, chart_fderiv hF hX h1 h2]
    simp only [mul_one, mul_zero, add_zero, zero_add]
    rw [mul_comm bφ cθ]
    exact cross_frameField_frameField (hF.nonzero _ hx) (hF.tangent _ hx) (bθ, cθ) (bφ, cφ)
  rw [hcross, inner_smul_right] at hcurl
  have hdet : (bθ * cφ - bφ * cθ) / ‖B (X u)‖ ^ 2 ≠ 0 :=
    div_ne_zero (chart_det_ne_zero hF hX h1 h2)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.nonzero _ hx)))
  have hz : (bθ * cφ - bφ * cθ) / ‖B (X u)‖ ^ 2 * inner ℝ (curl B (X u)) (gradient s (X u)) = 0 := by
    rw [← hcurl]; linarith
  exact (mul_eq_zero.1 hz).resolve_left hdet

/-- Step A3. On a surface with Boozer angles the current is tangent:
`curl B · ∇s = 0`. -/
theorem current_tangent (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X) :
    ∀ x ∈ leaf V s t, inner ℝ (curl B x) (gradient s x) = 0 := by
  rw [← hX.range_eq]
  rintro _ ⟨u, rfl⟩
  exact inner_curl_gradient_of_chart hF hX u

end Chart

end QS.Analytic
