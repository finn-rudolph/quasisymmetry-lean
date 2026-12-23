module

public import QS.Defs.AngularAction
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.CoreActionDense
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.UniformSpace.Cauchy

/-! A function off a `C¹` closed curve in `E3` whose differential extends
smoothly across the curve extends smoothly.

* `dense_segment_avoid`: from a point off the curve, the segments to a dense set of endpoints
  avoid the curve (the bad endpoints lie on the image of a `C¹` map of `ℝ²`).
* `local_estimate`: the mean value inequality `|f z - f y - df x (z - y)| ≤ ε |z - y|` for all
  `y, z` off the curve near `x`, first on segments avoiding the curve, then by density.
* `exists_extension_across_curve`: the limits along the complement give a smooth extension, with
  derivative `df`.
* `exists_label_function_extension`: the form used for the primitive in `CoreActionExtend`. -/

public section

namespace QS.CoreAction

open Set Filter Topology Metric
open scoped ContDiff

/-! ### Gluing along a set -/

theorem glue_of_mem {M : Type*} [AddMonoid M] {S : Set E3} {f g : E3 → M} {y : E3}
    (hy : y ∈ S) : (S.indicator f + Sᶜ.indicator g) y = f y := by
  rw [Pi.add_apply, Set.indicator_of_mem hy,
    Set.indicator_of_notMem (show y ∉ Sᶜ from fun h => h hy), add_zero]

theorem glue_of_not_mem {M : Type*} [AddMonoid M] {S : Set E3} {f g : E3 → M} {y : E3}
    (hy : y ∉ S) : (S.indicator f + Sᶜ.indicator g) y = g y := by
  rw [Pi.add_apply, Set.indicator_of_notMem hy, Set.indicator_of_mem (show y ∈ Sᶜ from hy),
    zero_add]

/-! ### Segments avoiding a curve -/

theorem dense_segment_avoid {γ : ℝ → E3} (hγ : Differentiable ℝ γ) {y : E3}
    (hy : y ∉ range γ) : Dense {z : E3 | Disjoint (segment ℝ y z) (range γ)} := by
  have hQ : Differentiable ℝ (fun q : ℝ × ℝ => y + q.1 • (γ q.2 - y)) := by fun_prop
  have hd := hQ.dense_compl_range_of_finrank_lt_finrank
    (by simp [Module.finrank_prod, finrank_euclideanSpace])
  refine hd.mono fun z hz => ?_
  rw [mem_ofPred_eq, Set.disjoint_left]
  rintro w hw ⟨τ, rfl⟩
  apply hz
  obtain ⟨a, b, ha, hb, hab, hw'⟩ := hw
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [add_zero] at hab
    subst hab
    apply hy
    exact ⟨τ, by rw [← hw', one_smul, zero_smul, add_zero]⟩
  refine ⟨(b⁻¹, τ), ?_⟩
  show y + b⁻¹ • (γ τ - y) = z
  have ha' : a = 1 - b := by linarith
  have h1 : γ τ - y = b • (z - y) := by
    rw [← hw', ha', smul_sub, sub_smul, one_smul]
    abel
  rw [h1, smul_smul, inv_mul_cancel₀ hb0, one_smul, add_sub_cancel]

/-- The mean value inequality near a point, for all pairs of points off the curve. -/
theorem local_estimate {γ : ℝ → E3} (hγ : Differentiable ℝ γ) (hΓc : IsClosed (range γ))
    {f : E3 → ℝ} {df : E3 → E3 →L[ℝ] ℝ} {x : E3} {δ ε : ℝ}
    (hf : ∀ y ∈ ball x δ \ range γ, HasFDerivAt f (df y) y)
    (hdfb : ∀ w ∈ ball x δ, ‖df w - df x‖ ≤ ε) :
    ∀ y ∈ ball x δ \ range γ, ∀ z ∈ ball x δ \ range γ,
      ‖f z - f y - df x (z - y)‖ ≤ ε * ‖z - y‖ := by
  intro y hy z hz
  have hgood : ∀ z' ∈ ball x δ, Disjoint (segment ℝ y z') (range γ) →
      ‖f z' - f y - df x (z' - y)‖ ≤ ε * ‖z' - y‖ := by
    intro z' hz' hdisj
    have hseg : segment ℝ y z' ⊆ ball x δ := (convex_ball x δ).segment_subset hy.1 hz'
    exact (convex_segment y z').norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun w hw => (hf w ⟨hseg hw, disjoint_left.1 hdisj hw⟩).hasFDerivWithinAt)
      (fun w hw => hdfb w (hseg hw)) (left_mem_segment ℝ y z') (right_mem_segment ℝ y z')
  have hOo : IsOpen (ball x δ \ range γ) := isOpen_ball.sdiff hΓc
  have hcl := (dense_segment_avoid hγ hy.2).open_subset_closure_inter hOo hz
  have hne := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hfz : ContinuousAt f z := (hf z hz).continuousAt
  have hc : ContinuousAt (fun z' => ‖f z' - f y - df x (z' - y)‖ - ε * ‖z' - y‖) z := by
    apply ContinuousAt.sub
    · exact ((hfz.sub continuousAt_const).sub
        ((df x).continuous.comp (continuous_id.sub continuous_const)).continuousAt).norm
    · exact continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm
  have := le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun z'
      (hz' : z' ∈ (ball x δ \ range γ) ∩ {z | Disjoint (segment ℝ y z) (range γ)}) =>
        sub_nonpos.2 (hgood z' hz'.1.1 hz'.2))
  linarith

/-- Limits along the complement exist at the curve. -/
theorem exists_tendsto_compl {γ : ℝ → E3} (hγ : Differentiable ℝ γ) (hΓc : IsClosed (range γ))
    {N : Set E3} (hN : IsOpen N) {f : E3 → ℝ} {df : E3 → E3 →L[ℝ] ℝ}
    (hdf : ContinuousOn df N) (hf : ∀ y ∈ N \ range γ, HasFDerivAt f (df y) y) {x : E3}
    (hx : x ∈ N) : ∃ c, Tendsto f (𝓝[(range γ)ᶜ] x) (𝓝 c) := by
  have hdense : Dense (range γ)ᶜ :=
    hγ.dense_compl_range_of_finrank_lt_finrank (by simp [finrank_euclideanSpace])
  have : (𝓝[(range γ)ᶜ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense.closure_eq ▸ mem_univ x)
  obtain ⟨δ₀, hδ₀, hbN⟩ := Metric.isOpen_iff.1 hN x hx
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 (hdf.continuousAt (hN.mem_nhds hx)) 1 one_pos
  set δ := min δ₀ δ₁ with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hδ₁
  have hest := local_estimate hγ hΓc (x := x) (δ := δ) (ε := 1) (f := f) (df := df)
    (fun y hy => hf y ⟨hbN (ball_subset_ball (min_le_left _ _) hy.1), hy.2⟩)
    (fun w hw => by rw [← dist_eq_norm]; exact (hδ₁' (lt_of_lt_of_le hw (min_le_right _ _))).le)
  set M := ‖df x‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  have hlip : ∀ y ∈ ball x δ \ range γ, ∀ z ∈ ball x δ \ range γ, dist (f z) (f y) ≤ M * ‖z - y‖ := by
    intro y hy z hz
    have h1 := hest y hy z hz
    have h2 : ‖df x (z - y)‖ ≤ ‖df x‖ * ‖z - y‖ := (df x).le_opNorm _
    rw [Real.dist_eq]
    have h3 : |f z - f y| ≤ ‖f z - f y - df x (z - y)‖ + ‖df x (z - y)‖ := by
      have := norm_add_le (f z - f y - df x (z - y)) (df x (z - y))
      rw [sub_add_cancel, Real.norm_eq_abs] at this
      exact this
    nlinarith [norm_nonneg (z - y)]
  have hcauchy : Cauchy (map f (𝓝[(range γ)ᶜ] x)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    set r := min δ (ε / (4 * M)) with hr
    have hr0 : 0 < r := lt_min hδ0 (by positivity)
    refine ⟨f '' ((range γ)ᶜ ∩ ball x r), image_mem_map (inter_mem_nhdsWithin _ (ball_mem_nhds x hr0)),
      ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    have hyb : y ∈ ball x δ \ range γ := ⟨ball_subset_ball (min_le_left _ _) hy.2, hy.1⟩
    have hzb : z ∈ ball x δ \ range γ := ⟨ball_subset_ball (min_le_left _ _) hz.2, hz.1⟩
    have h1 := hlip z hzb y hyb
    have hyx : ‖y - x‖ < r := by rw [← dist_eq_norm]; exact hy.2
    have hzx : ‖z - x‖ < r := by rw [← dist_eq_norm]; exact hz.2
    have hyz : ‖y - z‖ ≤ ‖y - x‖ + ‖z - x‖ := by
      have := norm_sub_le (y - x) (z - x)
      rwa [sub_sub_sub_cancel_right] at this
    have hr4 : r ≤ ε / (4 * M) := min_le_right _ _
    calc dist (f y) (f z) ≤ M * ‖y - z‖ := h1
      _ ≤ M * (2 * r) := by nlinarith
      _ ≤ M * (2 * (ε / (4 * M))) := by nlinarith
      _ < ε := by field_simp; nlinarith
  obtain ⟨c, hc⟩ := CompleteSpace.complete hcauchy
  exact ⟨c, hc⟩

/-- **Extension across a curve.** A function with derivative `df` off a closed `C¹` curve,
`df` smooth on an open `N`, extends smoothly to `N` by its limits along the complement. -/
theorem exists_extension_across_curve {γ : ℝ → E3} (hγ : Differentiable ℝ γ)
    (hΓc : IsClosed (range γ)) {N : Set E3} (hN : IsOpen N) {f : E3 → ℝ}
    {df : E3 → E3 →L[ℝ] ℝ} (hdf : ContDiffOn ℝ ∞ df N)
    (hf : ∀ y ∈ N \ range γ, HasFDerivAt f (df y) y) :
    ContDiffOn ℝ ∞
      ((range γ).indicator (fun x => limUnder (𝓝[(range γ)ᶜ] x) f) + (range γ)ᶜ.indicator f) N := by
  set Γ := range γ with hΓ
  set f' := Γ.indicator (fun x => limUnder (𝓝[Γᶜ] x) f) + Γᶜ.indicator f with hf'
  have hdfc : ContinuousOn df N := hdf.continuousOn
  -- `f'` is the limit of `f` along the complement at every point of `N`
  have hlim : ∀ w ∈ N, Tendsto f (𝓝[Γᶜ] w) (𝓝 (f' w)) := by
    intro w hw
    by_cases hwΓ : w ∈ Γ
    · rw [hf', glue_of_mem hwΓ]
      exact tendsto_nhds_limUnder (exists_tendsto_compl hγ hΓc hN hdfc hf hw)
    · rw [hf', glue_of_not_mem hwΓ]
      exact (hf w ⟨hw, hwΓ⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- the estimate for `f'` on small balls
  have hest : ∀ x ∈ N, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ball x δ,
      ‖f' z - f' x - df x (z - x)‖ ≤ ε * ‖z - x‖ := by
    intro x hx ε hε
    obtain ⟨δ₀, hδ₀, hbN⟩ := Metric.isOpen_iff.1 hN x hx
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 (hdfc.continuousAt (hN.mem_nhds hx)) ε hε
    set δ := min δ₀ δ₁ with hδ
    have hδ0 : 0 < δ := lt_min hδ₀ hδ₁
    have hbN' : ball x δ ⊆ N := (ball_subset_ball (min_le_left _ _)).trans hbN
    have h1 := local_estimate hγ hΓc (x := x) (δ := δ) (ε := ε) (f := f) (df := df)
      (fun y hy => hf y ⟨hbN' hy.1, hy.2⟩)
      (fun w hw => by
        rw [← dist_eq_norm]; exact (hδ₁' (lt_of_lt_of_le hw (min_le_right _ _))).le)
    refine ⟨δ, hδ0, fun z hz => ?_⟩
    have hxb : x ∈ ball x δ := mem_ball_self hδ0
    have hdense : Dense Γᶜ :=
      hγ.dense_compl_range_of_finrank_lt_finrank (by simp [finrank_euclideanSpace])
    have hnb : ∀ w, (𝓝[Γᶜ] w).NeBot := fun w =>
      mem_closure_iff_nhdsWithin_neBot.1 (hdense.closure_eq ▸ mem_univ w)
    have := hnb x
    have := hnb z
    have hT : Tendsto (fun q : E3 × E3 => ‖f q.2 - f q.1 - df x (q.2 - q.1)‖ - ε * ‖q.2 - q.1‖)
        (𝓝[Γᶜ] x ×ˢ 𝓝[Γᶜ] z) (𝓝 (‖f' z - f' x - df x (z - x)‖ - ε * ‖z - x‖)) := by
      have hx1 : Tendsto (fun q : E3 × E3 => q.1) (𝓝[Γᶜ] x ×ˢ 𝓝[Γᶜ] z) (𝓝 x) :=
        ((continuous_id.tendsto x).mono_left nhdsWithin_le_nhds).comp tendsto_fst
      have hz1 : Tendsto (fun q : E3 × E3 => q.2) (𝓝[Γᶜ] x ×ˢ 𝓝[Γᶜ] z) (𝓝 z) :=
        ((continuous_id.tendsto z).mono_left nhdsWithin_le_nhds).comp tendsto_snd
      have hfx : Tendsto (fun q : E3 × E3 => f q.1) (𝓝[Γᶜ] x ×ˢ 𝓝[Γᶜ] z) (𝓝 (f' x)) :=
        (hlim x hx).comp tendsto_fst
      have hfz : Tendsto (fun q : E3 × E3 => f q.2) (𝓝[Γᶜ] x ×ˢ 𝓝[Γᶜ] z) (𝓝 (f' z)) :=
        (hlim z (hbN' hz)).comp tendsto_snd
      exact (((hfz.sub hfx).sub (((df x).continuous.tendsto _).comp (hz1.sub hx1))).norm).sub
        (tendsto_const_nhds.mul (hz1.sub hx1).norm)
    have hev : ∀ᶠ q in 𝓝[Γᶜ] x ×ˢ 𝓝[Γᶜ] z,
        ‖f q.2 - f q.1 - df x (q.2 - q.1)‖ - ε * ‖q.2 - q.1‖ ≤ 0 := by
      have hxm : Γᶜ ∩ ball x δ ∈ 𝓝[Γᶜ] x := inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hxb)
      have hzm : Γᶜ ∩ ball x δ ∈ 𝓝[Γᶜ] z := inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hz)
      filter_upwards [prod_mem_prod hxm hzm] with q hq
      exact sub_nonpos.2 (h1 q.1 ⟨hq.1.2, hq.1.1⟩ q.2 ⟨hq.2.2, hq.2.1⟩)
    have := le_of_tendsto hT hev
    linarith
  -- derivative `df` at every point of `N`
  have hderiv : ∀ x ∈ N, HasFDerivAt f' (df x) x := by
    intro x hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := hest x hx ε hε
    filter_upwards [ball_mem_nhds (0 : E3) hδ] with h hh
    have hxh : x + h ∈ ball x δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [mem_ball, dist_zero_right] at hh
    have := hb (x + h) hxh
    rwa [add_sub_cancel_left] at this
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hN]
  exact ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt,
    hdf.congr fun x hx => (hderiv x hx).fderiv⟩

/-- The form used for the primitive: a smooth function off the axis of a filling whose
differential extends smoothly near the axis extends smoothly to the solid. -/
theorem exists_label_function_extension {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    {I : Set ℝ} (hF : IsAngularFilling U Γ B p s I) {f : E3 → ℝ} {N : Set E3}
    {df : E3 → E3 →L[ℝ] ℝ} (hf : ContDiffOn ℝ ∞ f (U \ Γ)) (hN : IsOpen N) (hΓN : Γ ⊆ N)
    (hNU : N ⊆ U) (hdf : ContDiffOn ℝ ∞ df N) (hfd : ∀ y ∈ N \ Γ, fderiv ℝ f y = df y) :
    ∃ f' : E3 → ℝ, ContDiffOn ℝ ∞ f' U ∧ Set.EqOn f' f (U \ Γ) := by
  obtain ⟨-, γ, L, hγ, hrange, -⟩ := hF.axis
  have hγd : Differentiable ℝ γ := hγ.contDiff.differentiable one_ne_zero
  have hΓc : IsClosed (range γ) :=
    (hγ.periodic.compact_of_continuous hγ.period_pos.ne' hγ.contDiff.continuous).isClosed
  have hV := isOpen_diff_core hF
  subst hrange
  have hfH : ∀ y ∈ N \ range γ, HasFDerivAt f (df y) y := fun y hy => by
    have hd : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (hV.mem_nhds ⟨hNU hy.1, hy.2⟩)).differentiableAt (by simp)
    rw [← hfd y hy]
    exact hd.hasFDerivAt
  have hext := exists_extension_across_curve hγd hΓc hN hdf hfH
  refine ⟨(range γ).indicator (fun x => limUnder (𝓝[(range γ)ᶜ] x) f) + (range γ)ᶜ.indicator f,
    fun y hy => ?_, fun y hy => glue_of_not_mem hy.2⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hyN : y ∈ N
  · exact hext.contDiffAt (hN.mem_nhds hyN)
  · have hyΓ : y ∉ range γ := fun h => hyN (hΓN h)
    have hev : ((range γ).indicator (fun x => limUnder (𝓝[(range γ)ᶜ] x) f) +
        (range γ)ᶜ.indicator f) =ᶠ[𝓝 y] f := by
      filter_upwards [hV.mem_nhds ⟨hy, hyΓ⟩] with z hz
      exact glue_of_not_mem hz.2
    exact (hf.contDiffAt (hV.mem_nhds ⟨hy, hyΓ⟩)).congr_of_eventuallyEq hev

end QS.CoreAction
