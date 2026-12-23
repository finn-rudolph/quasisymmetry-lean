module

public import QS.Proofs.InnerLine
import QS.Proofs.AnalyticConstantStrength
import Mathlib.Tactic.LinearCombination
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Regular leaves of an invariant (step C1.7)

Let `m` be an invariant. Over the interval `I` it is a smooth function of
the label, `m = a(s)`, so `∇m = a'(s) ∇s` there. Hence the normal current
`curl B · ∇m` and the ratio defects for the label `m` vanish over `I`,
because they do for `s` (steps A3 and A4), and by analyticity on the whole
solid. So the field is quasisymmetric, with the label `m`, on every
regular leaf of `m` (step A12), and every invariant is constant on such a
leaf. The same holds on the innermost set: invariants are constant on it
and their differentials vanish there (steps C3.2 and C3.3).
-/

public section

namespace QS.Inner

open Set Filter Topology Analytic JointBoozer
open scoped ContDiff

variable {U Γ C V G : Set E3} {B : E3 → E3} {p s m f T : E3 → ℝ} {D : ℕ → Set E3}
    {I : Set ℝ} {c : ℤ → E3 → ℂ} {t : ℝ} {x : E3}

/-- The part of the regular region over an open set of labels is a neighbourhood of its points. -/
theorem band_near (h : IsNestedEquilibrium U Γ B p s) (ho : IsOpen I)
    (hx : x ∈ U \ Γ) (ht : s x ∈ I) : ∀ᶠ z in 𝓝 x, z ∈ U \ Γ ∧ s z ∈ I :=
  (eventually_mem_set.mpr ((frameHyp h).isOpen.mem_nhds hx)).and
    (((frameHyp h).contDiffAt_label hx).continuousAt.eventually (ho.eventually_mem ht))

/-- Restrict to a segment with unit label velocity. -/
private theorem section_at (h : FrameHyp V B s) (hx : x ∈ V) :
    ∃ k : ℝ → E3, k (s x) = x ∧ ContDiffAt ℝ ∞ k (s x) ∧ ∀ᶠ t in 𝓝 (s x), s (k t) = t := by
  obtain ⟨v, hv⟩ := label_surj (h.regular _ hx) 1
  let k := fun t : ℝ => x + t • v
  have hk : ContDiff ℝ ∞ k := contDiff_const.add (contDiff_id.smul contDiff_const)
  have he : k 0 = x := by simp [k]
  have hs : ContDiffAt ℝ ∞ s (k 0) := he.symm ▸ h.contDiffAt_label hx
  have hc := hs.comp 0 hk.contDiffAt
  have hd : HasDerivAt k v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hd' := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [he, hv] at hd'
  have hf : HasFDerivAt (s ∘ k) (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) 0 := by
    convert hd'.hasFDerivAt using 1
    ext
    simp
  let e := hc.toOpenPartialHomeomorph (s ∘ k) hf (by simp)
  have h0 : 0 ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hf (by simp)
  have e0 : e 0 = s x := congrArg s he
  rw [← e0]
  have hinv : ContDiffAt ℝ ∞ e.symm (e 0) := hc.to_localInverse hf (by simp)
  refine ⟨k ∘ e.symm, by rw [Function.comp_apply, e.left_inv h0, he],
    hk.contDiffAt.comp _ hinv, ?_⟩
  filter_upwards [e.open_target.mem_nhds (e.map_source h0)] with z hz
  exact e.right_inv hz

variable (d : ClosedData U Γ B p s I T c)
include d

/-- Over the interval an invariant is a smooth function of the label:
`f = a(s)` and `∇f = a'(s) ∇s`. -/
theorem profile (hf : Inv U Γ s I f) :
    ∃ a : ℝ → ℝ, (∀ t ∈ I, ContDiffAt ℝ ∞ a t) ∧
      ∀ x ∈ U \ Γ, s x ∈ I → f x = a (s x) ∧ gradient f x = deriv a (s x) • gradient s x := by
  have choosePt (t : ℝ) : ∃ z, t ∈ I → z ∈ leaf (U \ Γ) s t := by
    by_cases h : t ∈ I
    · obtain ⟨z, hz, he⟩ := d.band.1 h
      exact ⟨z, fun _ => ⟨hz, he⟩⟩
    exact ⟨0, fun h' => (h h').elim⟩
  choose z hz using choosePt
  let a := fun t => f (z t)
  have he (x) (hx : x ∈ U \ Γ) (ht : s x ∈ I) : f x = a (s x) :=
    hf.2 _ ht _ ⟨hx, rfl⟩ _ (hz _ ht)
  have ha (t) (ht : t ∈ I) : ContDiffAt ℝ ∞ a t := by
    obtain ⟨x, hx, rfl⟩ := d.band.1 ht
    obtain ⟨k, hk, hc, hsk⟩ := section_at (frameHyp d.eq) hx
    have hc' : ContDiffAt ℝ ∞ f (k (s x)) := by rw [hk]; exact (hf.1 x hx.1).contDiffAt
    apply (hc'.comp _ hc).congr_of_eventuallyEq
    filter_upwards [hsk, hc.continuousAt.eventually ((frameHyp d.eq).isOpen.eventually_mem
      (show k (s x) ∈ U \ Γ by rwa [hk])), d.band.2.1.eventually_mem ht] with r hr hkr hI
    exact (hf.2 r hI _ (hz _ hI) _ ⟨hkr, hr⟩)
  refine ⟨a, ha, fun x hx ht => ⟨he x hx ht, ?_⟩⟩
  have eq : f =ᶠ[𝓝 x] a ∘ s :=
    (band_near d.eq d.band.2.1 hx ht).mono fun y hy => he y hy.1 hy.2
  have hd := ((ha _ ht).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt x
    (((frameHyp d.eq).contDiffAt_label hx).differentiableAt (by simp)).hasFDerivAt
  apply ext_inner_right ℝ
  intro v
  rw [← fderiv_eq_inner_gradient, eq.fderiv_eq, hd.fderiv, smul_apply, real_inner_smul_left,
    ← fderiv_eq_inner_gradient, smul_eq_mul]

/-- An analytic function on the solid that vanishes over the interval vanishes on the solid. -/
theorem spread {g : E3 → ℝ} (hg : AnalyticOnNhd ℝ g U)
    (he : ∀ x ∈ U \ Γ, s x ∈ I → g x = 0) : ∀ x ∈ U, g x = 0 := by
  obtain ⟨t, ht⟩ := d.band.2.2.2
  obtain ⟨x, hx, rfl⟩ := d.band.1 ht
  exact fun _ hy => hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (connected_solid d.eq.solid).2 hx.1
    ((band_near d.eq d.band.2.1 hx ht).mono fun y hh => he _ hh.1 hh.2) hy

/-- For an invariant `m`, `curl B · ∇m = 0` on the solid. -/
theorem current (hm : Inv U Γ s I m) : ∀ x ∈ U, inner ℝ (curl B x) (gradient m x) = 0 := by
  obtain ⟨a, -, h⟩ := profile d hm
  refine spread d (analytic_current d.an hm.1) fun x hx ht => ?_
  obtain ⟨X, _, _, _, hX, -⟩ := d.qs _ ht
  rw [(h x hx ht).2, inner_smul_right, current_tangent (frameHyp d.eq) hX x ⟨hx, rfl⟩, mul_zero]

omit d in
private theorem reframe (B : E3 → E3) {a : ℝ} (ha : gradient m x = a • gradient s x)
    (v : ℝ × ℝ) :
    frameField B m v.1 v.2 x = frameField B s v.1 (v.2 * a) x := by
  simp only [frameField, ha, cross_smul_left, smul_smul]

omit d in
private theorem reslope (B : E3 → E3) {a : ℝ} (ha : gradient m x = a • gradient s x) :
    slope B m (0,1) x = a * slope B s (0,1) x := by
  have he : frameField B m 0 1 x = a • frameField B s 0 1 x := by
    simp only [frameField, ha, cross_smul_left, zero_smul, zero_add, one_smul]
    exact smul_comm _ _ _
  simp only [QS.Analytic.slope, he, map_smul, smul_eq_mul]

/-- For an invariant `m`, the ratio defects with the label `m` vanish on the solid. -/
theorem ratio (hm : Inv U Γ s I m) (v : ℝ × ℝ) : ∀ x ∈ U, ratioDefect B m v x = 0 := by
  obtain ⟨a, ha, h⟩ := profile d hm
  refine spread d (analytic_ratioDefect d.an hm.1 d.eq.nonzero v) fun x hx ht => ?_
  have hF := frameHyp d.eq
  have hs := hF.contDiffAt_label hx
  have hd : DifferentiableAt ℝ (deriv a) (s x) :=
    ((ha _ ht).derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
  have hh := hd.hasDerivAt.comp_hasFDerivAt x (hs.differentiableAt (by simp)).hasFDerivAt
  have h1 : slope B m (1,0) = slope B s (1,0) := by funext y; simp [QS.Analytic.slope, frameField]
  have h2 : slope B m (0,1) =ᶠ[𝓝 x] (deriv a ∘ s) * slope B s (0,1) :=
    (band_near d.eq d.band.2.1 hx ht).mono fun y hy => reslope B (h y hy.1 hy.2).2
  have he := (contDiffAt_slope (n := ∞) (hF.contDiffAt_field hx) hs
    (hF.nonzero x hx) (0,1)).differentiableAt (by simp)
  let w := (v.1, v.2 * deriv a (s x))
  have hz := ratioDefect_eq_zero hF (d.qs _ ht) w x ⟨hx,rfl⟩
  unfold ratioDefect at hz ⊢
  rw [h1, h2.eq_of_nhds, h2.fderiv_eq, fderiv_mul hh.differentiableAt he, hh.fderiv,
    reframe B (h x hx ht).2]
  simp only [Pi.mul_apply, Function.comp_apply, add_apply, smul_apply,
    smul_eq_mul, fderiv_eq_inner_gradient s, inner_gradient_frameField (hF.tangent _ hx),
    mul_zero, add_zero]
  dsimp only [w] at hz
  linear_combination deriv a (s x) * hz

/-- An invariant with nonzero gradient on an open set satisfies the frame hypotheses there. -/
theorem frame (hm : Inv U Γ s I m) (ho : IsOpen V) (hu : V ⊆ U)
    (hr : ∀ x ∈ V, gradient m x ≠ 0) : FrameHyp V B m :=
  ⟨ho, d.eq.equilibrium.field_smooth.mono hu, fun x hx =>
    (hm.1 x (hu hx)).contDiffAt.contDiffWithinAt, fun x hx => d.eq.nonzero x (hu hx),
    hr, fun x hx => d.tangent _ hm x (hu hx)⟩

/-- Step C1.7 (c). The field is quasisymmetric, with the label `m`, on
every regular leaf of an invariant `m`. -/
theorem regular_qs (hm : Inv U Γ s I m) (hc : Regular U m C) : IsQuasisymmetricOn C B m := by
  obtain ⟨V, t, ho, hu, hr, rfl⟩ := hc.level
  exact quasisymmetricOn_of_current_ratio (frame d hm ho hu hr)
    (fun x hx => d.eq.equilibrium.solenoidal _ (hu hx))
    (fun x hx => current d hm _ (hu hx)) hc.compact hc.conn
    (fun v x hx => ratio d hm v _ (hu hx.1))

/-- Step C1.7 (b). Every invariant is constant on a regular leaf of an invariant. -/
theorem regular_const (hm : Inv U Γ s I m) (hc : Regular U m C) (hf : Inv U Γ s I f) :
    ∀ x ∈ C, ∀ y ∈ C, f x = f y := by
  obtain ⟨X, _, _, _, hX, -⟩ := regular_qs d hm hc
  obtain ⟨V, t, ho, hu, hr, rfl⟩ := hc.level
  have hF := frame d hm ho hu hr
  obtain ⟨A, hA⟩ := chart_basis hF hX
  have hd (u) := (hf.1 (X u) (hu (chart_mem hX u).1)).differentiableAt
  have hz : ∀ u, fderiv ℝ (f ∘ X) u = 0 := by
    intro u
    have hx := hu (chart_mem hX u).1
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_comp _ (hd u) (chart_differentiable hX u), ContinuousLinearMap.comp_apply, hA,
      fderiv_eq_inner_gradient, frameField, inner_smul_right, inner_add_right, inner_smul_right,
      inner_smul_right, ← inner_cross_eq, d.parallel _ _ hf hm _ hx, inner_zero_left,
      real_inner_comm, d.tangent _ hf _ hx]
    simp
  rw [← hX.range_eq]
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact is_const_of_fderiv_eq_zero (fun z => (hd z).comp z (chart_differentiable hX z)) hz u v

/-- Every invariant is constant on the innermost set. -/
theorem core_const (hm : Inv U Γ s I m) (g : Core U m G D) (hf : Inv U Γ s I f)
    {x y : E3} (hx : x ∈ G) (hy : y ∈ G) : f x = f y :=
  g.constant hf.1.continuousOn (fun j => regular_const d hm (g.filled j).regular hf)
    d.eq.equilibrium.isOpen hx hy

/-- The differential of every invariant vanishes on the innermost set: its points are critical. -/
theorem core_flat (hm : Inv U Γ s I m) (g : Core U m G D) (hx : x ∈ G)
    (hf : Inv U Γ s I f) : fderiv ℝ f x = 0 :=
  g.differential hx (hf.1 x (g.sub hx)).differentiableAt
    (fun _ hz => core_const d hm g hf hz hx)
    (fun j => regular_const d hm (g.filled j).regular hf)

end QS.Inner
