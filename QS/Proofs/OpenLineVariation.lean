module

public import QS.Proofs.OpenLinePeriods
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The variation of a period (step B3)

The flow `Φ_τ` of `Y = B/F` changes the magnetic one-form by

  `B(Φ_τ x) · DΦ_τ(x) v = B(x) · v + dp(x) v · ∫₀^τ dσ / F(Φ_σ x)`,

because the derivative of `B · dx` along `Y` is `dp/F` by force balance,
and `p` is constant on field lines. At a period `T` this gives
`dT = -(∫₀^T dτ/F) dp`. On a compact invariant neighbourhood `1/F` and `dp`
are bounded, so the derivative of `log T` is bounded by a constant that
does not depend on the period.
-/

noncomputable section

namespace QS.OpenLine

open Filter Set Topology SmoothFlow
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}
    {x : E3} {t : ℝ}

/-- The pressure is constant on field lines. -/
public theorem pressure_invariant (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (t : ℝ) : p (φ (t,x)) = p x := by
  apply hf.first_integral (h.equilibrium.pressure_smooth.differentiableOn (by simp)) _ hx t
  intro y hy
  rw [Y, map_smul, fderiv_eq_inner_gradient, ← h.equilibrium.balance _ hy,
    inner_cross_self_right, smul_zero]

/-- Initial-condition variation. -/
private def var (φ : ℝ × E3 → E3) (x v : E3) (t : ℝ) : E3 :=
  fderiv ℝ φ (t,x) (0,v)

private theorem time_variation (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (t : ℝ) (v : E3) :
    HasDerivAt (var φ x v) (fderiv ℝ (Y B) (φ (t,x)) (var φ x v t)) t := by
  have hc : ContDiffAt ℝ 2 φ (t,x) := (hf.analytic hx t).contDiffAt
  have hsym := hc.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd := (hf.analytic hx t).fderiv.differentiableAt.hasFDerivAt
  have h1 := (hd.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E3)) (t,x)))
  have he : (Y B ∘ φ) =ᶠ[𝓝 (t,x)] fun z => fderiv ℝ φ z (1,0) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hf.isOpen.mem_nhds hx)] with z hz
    simp [flow_deriv hf (show z.2 ∈ U from hz)]
  have hw := ((hf.field _ (hf.mem hx t)).differentiableAt.hasFDerivAt.comp (t,x)
    (hf.analytic hx t).differentiableAt.hasFDerivAt).congr_of_eventuallyEq he.symm
  have h2 := congrArg (fun L => L ((0 : ℝ),v)) (h1.unique hw)
  have h3 := (hd.clm_apply (hasFDerivAt_const ((0 : ℝ),v) (t,x))).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, zero_apply] at h2 h3
  unfold var
  rw [hsym (1,0) (0,v), h2] at h3
  exact h3

private theorem form_match (hn : B x ≠ 0) : inner ℝ (B x) (Y B x) = 1 := by
  rw [Y_eq_frame B (fun _ => 0)]
  exact JointBoozer.inner_frameField hn 1 0

private theorem form_deriv (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (v : E3) :
    inner ℝ (fderiv ℝ B x (Y B x)) v + inner ℝ (B x) (fderiv ℝ (Y B) x v) =
      (F B x)⁻¹ * fderiv ℝ p x v := by
  have hB := (h.equilibrium.field_smooth.contDiffAt (hf.isOpen.mem_nhds hx)).differentiableAt
    (by simp)
  have hd := hB.hasFDerivAt.inner ℝ (hf.field _ hx).differentiableAt.hasFDerivAt
  have he : (fun y => inner ℝ (B y) (Y B y)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hf.isOpen.mem_nhds hx] with y hy using form_match (h.nonzero _ hy)
  have hh := congrArg (fun L => L v) (hd.unique
    ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq he))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at hh
  have hc := inner_fderiv_sub_inner_fderiv B x (Y B x) v
  have hp : inner ℝ (cross (curl B x) (Y B x)) v = (F B x)⁻¹ * fderiv ℝ p x v := by
    rw [Y, cross_smul_right, h.equilibrium.balance _ hx, real_inner_smul_left,
      fderiv_eq_inner_gradient]
  rw [hp] at hc
  linarith

private theorem pressure_var (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (t : ℝ) (v : E3) :
    fderiv ℝ p (φ (t,x)) (var φ x v t) = fderiv ℝ p x v := by
  have hd (y) (hy : y ∈ U) := (h.equilibrium.pressure_smooth.contDiffAt
    (hf.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have he : (fun y => p (φ (t,y))) =ᶠ[𝓝 x] p := by
    filter_upwards [hf.isOpen.mem_nhds hx] with y hy using pressure_invariant h hf hy t
  have h₁ := (hf.analytic hx t).differentiableAt.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  have h₂ := (hd _ (hf.mem hx t)).hasFDerivAt.comp x h₁
  have h₃ := congrArg (fun L => L v) (h₂.unique ((hd x hx).hasFDerivAt.congr_of_eventuallyEq he))
  simpa [var] using h₃

private theorem pullback_deriv (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (v : E3) (t : ℝ) :
    HasDerivAt (fun r => inner ℝ (B (φ (r,x))) (var φ x v r))
      ((F B (φ (t,x)))⁻¹ * fderiv ℝ p x v) t := by
  have hb := (h.equilibrium.field_smooth.contDiffAt (hf.isOpen.mem_nhds
    (hf.mem hx t))).differentiableAt (by simp)
  have h1 := hb.hasFDerivAt.comp_hasDerivAt t (hf.deriv hx t)
  have h2 := h1.inner ℝ (time_variation hf hx t v)
  rw [← pressure_var h hf hx t v, ← form_deriv h hf (hf.mem hx t)]
  simpa [Function.comp_def, add_comm] using! h2

private theorem var_space (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (t : ℝ) (v : E3) :
    var φ x v t = fderiv ℝ (fun y => φ (t,y)) x v := by
  simp [var, flow_deriv hf hx]

private theorem var_zero (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (v : E3) :
    var φ x v 0 = v := by
  have he : (fun y => φ (0,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [hf.isOpen.mem_nhds hx] with y hy using hf.zero hy
  rw [var_space hf hx, he.fderiv_eq, fderiv_id]
  rfl

/-- The pullback of the magnetic one-form `B · dx` by the flow of `Y = B/|B|²`
changes at the rate `dp/|B|²`, by force balance:
`⟨B(Φ_t x), DΦ_t(x) v⟩ = ⟨B x, v⟩ + (∫₀ᵗ dr/|B|²(Φ_r x)) · dp(x) v`. -/
public theorem magnetic_pullback (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (v : E3) (t : ℝ) :
    inner ℝ (B (φ (t,x))) (fderiv ℝ (fun y => φ (t,y)) x v) =
    inner ℝ (B x) v + (∫ r in (0 : ℝ)..t, (F B (φ (r,x)))⁻¹) * fderiv ℝ p x v := by
  have hc : Continuous (fun r => (F B (φ (r,x)))⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    exact ((F_analytic ha _ (hf.mem hx r)).continuousAt.comp
      (f := fun u => φ (u,x)) (hf.deriv hx r).continuousAt).inv₀ (F_pos (h.nonzero _ (hf.mem hx r))).ne'
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun r _ => pullback_deriv h hf hx v r)
    ((hc.mul continuous_const).intervalIntegrable _ _)
  rw [hf.zero hx, var_zero hf hx, var_space hf hx, intervalIntegral.integral_mul_const] at H
  rw [H, add_sub_cancel]

variable {T : E3 → ℝ}

private theorem var_return (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (hT : DifferentiableAt ℝ T x)
    (he : ∀ᶠ y in 𝓝 x, φ (T y,y) = y) (v : E3) :
    inner ℝ (B x) (var φ x v (T x)) - inner ℝ (B x) v = -fderiv ℝ T x v := by
  have h1 := (hf.analytic hx (T x)).differentiableAt.hasFDerivAt.comp x (f := fun z => (T z,z))
    (hT.hasFDerivAt.prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  have h2 := congrArg (fun L => L v) (h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq he))
  change fderiv ℝ φ (T x, x) (fderiv ℝ T x v, v) = v at h2
  rw [flow_deriv hf hx, he.self_of_nhds, ← var_space hf hx] at h2
  have h3 := congrArg (inner ℝ (B x)) h2
  rw [inner_add_right, inner_smul_right, form_match (h.nonzero _ hx), mul_one] at h3
  linarith

/-- The derivative of any differentiable branch of return times `T`, with
`Φ_{T(y)}(y) = y` near `x`: `dT = -(∫₀ᵀ dr/|B|²) dp`. Apply the pullback formula at the
return time and differentiate the return equation. -/
public theorem period_deriv (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (hT : DifferentiableAt ℝ T x)
    (he : ∀ᶠ y in 𝓝 x, φ (T y,y) = y) (v : E3) :
    fderiv ℝ T x v = -(∫ r in (0 : ℝ)..T x, (F B (φ (r,x)))⁻¹) * fderiv ℝ p x v := by
  have H := magnetic_pullback h hb hf hx v (T x)
  rw [he.self_of_nhds, ← var_space hf hx (T x) v] at H
  have R := var_return h hf hx hT he v
  rw [neg_mul]
  linarith

/-- The flow of `Y` maps the axis to itself. -/
public theorem flow_axis (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ Γ) (r : ℝ) : φ (r,x) ∈ Γ := by
  by_contra hn
  have hm := on_leaf h hf (show φ (r,x) ∈ leaf (U \ Γ) s (s (φ (r,x)))
    from ⟨⟨hf.mem (h.axis.1 hx) r, hn⟩, rfl⟩) (-r)
  rw [← hf.add (h.axis.1 hx), neg_add_cancel, hf.zero (h.axis.1 hx)] at hm
  exact hm.1.2 hx

/-- The part of the solid inside a flux surface lies in the solid. -/
public theorem inside_subset (h : IsNestedEquilibrium U Γ B p s) (b : ℝ) :
    inside U Γ s b ⊆ U := union_subset h.axis.1 (fun _ hy => hy.1.1)

/-- The flow of `Y` maps the part of the solid inside a flux surface to itself. -/
public theorem flow_inside (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) {b : ℝ} (hx : x ∈ inside U Γ s b) (r : ℝ) :
    φ (r,x) ∈ inside U Γ s b := by
  rcases hx with hx | ⟨hx, hx'⟩
  · exact Or.inl (flow_axis h hf hx r)
  · have hm := on_leaf h hf (show x ∈ leaf (U \ Γ) s (s x) from ⟨hx, rfl⟩) r
    exact Or.inr ⟨hm.1, hm.2.trans_le hx'⟩

/-- The label is an open map near every regular point. -/
public theorem nearby_label (h : IsNestedEquilibrium U Γ B p s) (hx : x ∈ U \ Γ) :
    map s (𝓝 x) = 𝓝 (s x) := by
  have hs := h.label.smooth.contDiffAt ((Analytic.isOpen_regular h).mem_nhds hx)
  have hsurj : Function.Surjective (fderiv ℝ s x) := by
    let w := gradient s x
    have hw : w ≠ 0 := h.label.regular _ hx
    intro r
    refine ⟨(r / ‖w‖ ^ 2) • w, ?_⟩
    rw [map_smul, fderiv_eq_inner_gradient, show gradient s x = w from rfl, real_inner_self_eq_norm_sq,
      smul_eq_mul, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))]
  exact (hs.hasStrictFDerivAt (hs.differentiableAt (by simp)).hasFDerivAt
    (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)

/-- Above every attained label there is a larger attained label. -/
public theorem larger_label (h : IsNestedEquilibrium U Γ B p s) (hx : x ∈ U \ Γ) :
    ∃ b, s x < b ∧ b ∈ s '' (U \ Γ) := by
  have him : s '' (U \ Γ) ∈ 𝓝 (s x) := by
    rw [← nearby_label h hx]
    exact image_mem_map ((Analytic.isOpen_regular h).mem_nhds hx)
  exact ((frequently_gt_nhds (s x)).and_eventually
    (show ∀ᶠ r in 𝓝 (s x), r ∈ s '' (U \ Γ) from him)).exists

/-- Every point of the solid has a neighbourhood of the form `Γ ∪ {s ≤ b}`. -/
public theorem inside_nhds (h : IsNestedEquilibrium U Γ B p s) (hx : x ∈ U) :
    ∃ b ∈ s '' (U \ Γ), inside U Γ s b ∈ 𝓝 x := by
  by_cases hm : x ∈ Γ
  · obtain ⟨y, hy, -⟩ := h.label.small 1 one_pos
    exact ⟨s y, ⟨y, hy, rfl⟩, mem_interior_iff_mem_nhds.mp
      ((h.label.enclosed _ ⟨y, hy, rfl⟩).2 hm)⟩
  · have hr : x ∈ U \ Γ := ⟨hx, hm⟩
    obtain ⟨b, hb, hb'⟩ := larger_label h hr
    refine ⟨b, hb', ?_⟩
    have hs := h.label.smooth.contDiffAt ((Analytic.isOpen_regular h).mem_nhds hr)
    filter_upwards [(Analytic.isOpen_regular h).mem_nhds hr, hs.continuousAt.eventually (gt_mem_nhds hb)]
      with y hy hsy using Or.inr ⟨hy, le_of_lt hsy⟩

/-- Step B3. Near every point the derivative of `log T` is bounded by one
constant for all local period functions `T`, however large the period. -/
public theorem log_period_bound (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ T : E3 → ℝ, DifferentiableAt ℝ T y → 0 < T y →
      (∀ᶠ z in 𝓝 y, φ (T z,z) = z) → ‖fderiv ℝ (Real.log ∘ T) y‖ ≤ C := by
  obtain ⟨b, hb', hxK⟩ := inside_nhds h hx
  let K := inside U Γ s b
  have hk := (h.label.enclosed b hb').1
  have hku := inside_subset h b
  have hc : ContinuousOn (fun z => (F B z)⁻¹) K := fun z hz =>
    ((F_analytic hb _ (hku hz)).continuousAt.inv₀ (F_pos (h.nonzero _ (hku hz))).ne').continuousWithinAt
  obtain ⟨A, ha⟩ := hk.exists_bound_of_continuousOn hc
  obtain ⟨D, hd⟩ := hk.exists_bound_of_continuousOn
    ((h.equilibrium.pressure_smooth.continuousOn_fderiv_of_isOpen hf.isOpen (by simp)).mono hku)
  have hA := (norm_nonneg _).trans (ha x (mem_of_mem_nhds hxK))
  have hD := (norm_nonneg _).trans (hd x (mem_of_mem_nhds hxK))
  refine ⟨A * D + 1, by positivity, ?_⟩
  filter_upwards [hxK] with y hy
  intro T hT hp he
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T y)
    (f := fun r => (F B (φ (r,y)))⁻¹) (C := A) (fun r _ => ha _ (flow_inside h hf hy r))
  rw [sub_zero, abs_of_pos hp] at hi
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Function.comp_def, (hT.hasFDerivAt.log hp.ne').fderiv, smul_apply,
    period_deriv h hb hf (hku hy) hT he]
  have hv := (fderiv ℝ p y).le_of_opNorm_le (hd y hy) v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show A * D ≤ A * D + 1 by linarith) (norm_nonneg v))
  simp only [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, norm_mul, norm_neg]
  rw [inv_mul_le_iff₀ hp]
  exact (mul_le_mul hi hv (norm_nonneg _) (by positivity)).trans_eq (by ring)

end QS.OpenLine
