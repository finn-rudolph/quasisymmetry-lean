module

public import QS.Proofs.CoreTraceFlat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Removal of the pole at a flat point. The elementary mean value
estimate works as well for vector-valued functions, in particular for
the derivative of the numerator of a quotient. -/

public section
namespace QS.CoreTrace.Radial
open Set Filter Topology CoreVariation
open scoped ContDiff

/-- Squared distance to the chosen point. -/
@[expose] noncomputable def radius (x y : E3) : ℝ := ‖y - x‖ ^ 2

theorem radius_smooth (x : E3) : ContDiff ℝ ∞ (radius x) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

theorem radius_pos {x y : E3} (hne : y ≠ x) : 0 < radius x y :=
  pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2

section Decay
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E3}

theorem flat_value {f : E3 → F} (hz : IsFlatAt f x) : f x = 0 := by
  have hh := congrArg norm (hz 0)
  rwa [norm_iteratedFDeriv_zero, norm_zero, norm_eq_zero] at hh

theorem flat_decay (m : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E3 → G}, ContDiff ℝ ∞ f → IsFlatAt f x → ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ ‖y - x‖ ^ m := by
  induction m with
  | zero =>
    intro G _ _ f hf hz
    have ht := hf.continuous.continuousAt (x := x) |>.norm
    have he := ht.eventually (gt_mem_nhds (show ‖f x‖ < 1 by simp [flat_value hz]))
    filter_upwards [he] with y hy
    rw [pow_zero]
    exact le_of_lt hy
  | succ m ih =>
    intro G _ _ f hf hz
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
      (ih (hf.fderiv_right (by simp)) hz.fderivFlat)
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    have hderiv : ∀ z ∈ Metric.closedBall x (dist y x), ‖fderiv ℝ f z‖ ≤ ‖y - x‖ ^ m := by
      intro z hz'
      have hzy := Metric.mem_closedBall.mp hz'
      exact (hb (hzy.trans_lt (Metric.mem_ball.mp hy))).trans
        (pow_le_pow_left₀ (norm_nonneg _) (by simpa only [dist_eq_norm] using hzy) _)
    have h := (convex_closedBall x (dist y x)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by simp) z) hderiv (Metric.mem_closedBall_self dist_nonneg)
      (Metric.mem_closedBall.mpr le_rfl)
    rwa [flat_value hz, sub_zero, ← pow_succ] at h

/-- All powers of squared distance may be divided out of a smooth flat
function while retaining a zero derivative at the center. -/
theorem flat_pole_deriv {f : E3 → F} (hf : ContDiff ℝ ∞ f) (hz : IsFlatAt f x) (k : ℕ) :
    HasFDerivAt (fun y => (radius x y ^ k)⁻¹ • f y) (0 : E3 →L[ℝ] F) x := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [flat_value hz, smul_zero, zero_apply, sub_zero]
  have ht : Tendsto (fun y => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa only [Pi.sub_apply, id_eq, sub_self, norm_zero] using (continuousAt_id.sub
      (continuousAt_const (y := x)) : ContinuousAt (fun y => y - x) x).norm.tendsto
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ ht
  filter_upwards [flat_decay (2*k+2) hf hz] with y hy
  by_cases h : y = x
  · simp [h]
  have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (radius_pos h).le k)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
    (inv_nonneg.mpr (pow_nonneg (radius_pos h).le k))) (inv_nonneg.mpr hn.le)).trans ?_
  rw [radius, ← pow_mul, pow_add]
  field_simp
  exact le_rfl

theorem flat_pole_cont {f : E3 → F} (hf : ContDiff ℝ ∞ f) (hz : IsFlatAt f x) (k : ℕ) :
    Continuous (fun y => (radius x y ^ k)⁻¹ • f y) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases h : y = x
  · subst y; exact (flat_pole_deriv hf hz k).continuousAt
  exact ((((radius_smooth x).continuous.continuousAt.pow k).inv₀
    (pow_ne_zero _ (radius_pos h).ne')).smul hf.continuous.continuousAt)

end Decay

theorem flat_quotient {x : E3} {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : IsFlatAt f x) (k : ℕ) : ContDiff ℝ 1 (fun y => f y / radius x y ^ k) := by
  let D := fun y => radius x y ^ k
  have hD : ContDiff ℝ ∞ D := (radius_smooth x).pow k
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hp : Continuous fun y => f y / D y ^ 2 := by
    simpa only [D, ← pow_mul, smul_eq_mul, div_eq_inv_mul] using flat_pole_cont hf hz (k*2)
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨fun y =>
    (D y)⁻¹ • fderiv ℝ f y - (f y / D y ^ 2) • fderiv ℝ D y,
    (flat_pole_cont hf' hz.fderivFlat k).sub
      (hp.smul (hD.continuous_fderiv (by simp))), fun y => ?_⟩
  by_cases h : y = x
  · subst y
    simp only [flat_value hz, flat_value hz.fderivFlat, zero_div, smul_zero, zero_smul, sub_zero]
    simpa only [smul_eq_mul, div_eq_inv_mul] using flat_pole_deriv hf hz k
  exact hasFDerivAt_div' (hf.differentiable (by simp) y).hasFDerivAt
    (hD.differentiable (by simp) y).hasFDerivAt (pow_ne_zero _ (radius_pos h).ne')

end QS.CoreTrace.Radial
