module

public import QS.Defs.Filling
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Small leaves near the core of an angular filling.

Only the topological fields of `IsAngularFilling` enter: the open regular region, continuity
of the label there, `enclosed` and `shrinking`. No regularity of the label, the action or any
profile at `Γ` is used.

* `frontier_inside_subset`: the frontier of `inside t` lies in the leaf at `t`.
* `exists_leaf_of_isPreconnected`: a connected set from a core point to a point outside
  `inside t` meets the leaf at `t`.
* `eventually_disjoint_inside`: a compact set off `Γ` misses `inside t` for all small `t`.
* `exists_leaf_near`: every core point is a limit of points of every sufficiently small leaf
  (the complement of the C¹ curve `Γ` is dense).
* `two_rays`: both rays of a line through a core point meet each sufficiently small leaf.
* `fderiv_eq_zero_of_leafwise`: a function constant on `Γ` and on each small leaf has zero
  differential on `Γ` wherever it is differentiable (use both rays on any normal line). -/

public section

namespace QS

namespace Axial

open Set Filter Topology

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

theorem inside_mono {t t' : ℝ} (htt' : t ≤ t') : inside U Γ s t ⊆ inside U Γ s t' := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr ⟨hx.1, le_trans hx.2 htt'⟩

theorem leaf_subset_inside {t : ℝ} : leaf (U \ Γ) s t ⊆ inside U Γ s t :=
  fun _ hx => Or.inr ⟨hx.1, le_of_eq hx.2⟩

theorem leaf_disjoint_core {t : ℝ} {x : E3} (hx : x ∈ leaf (U \ Γ) s t) : x ∉ Γ := hx.1.2

/-- The frontier of the solid enclosed by a regular level lies in that level. -/
theorem frontier_inside_subset (h : IsAngularFilling U Γ B p s I) {t : ℝ} (ht : t ∈ I) :
    frontier (inside U Γ s t) ⊆ leaf (U \ Γ) s t := by
  intro y hy
  have hclosed : IsClosed (inside U Γ s t) := (h.enclosed t ht).1.isClosed
  have hyin : y ∈ inside U Γ s t := by
    have := frontier_subset_closure hy
    rwa [hclosed.closure_eq] at this
  have hynint : y ∉ interior (inside U Γ s t) := hy.2
  rcases hyin with hyΓ | hyV
  · exact absurd ((h.enclosed t ht).2 hyΓ) hynint
  · refine ⟨hyV.1, ?_⟩
    by_contra hne
    have hlt : s y < t := lt_of_le_of_ne hyV.2 hne
    apply hynint
    have hopen : IsOpen ((U \ Γ) ∩ s ⁻¹' Iio t) :=
      h.label.smooth.continuousOn.isOpen_inter_preimage h.label.isOpen isOpen_Iio
    refine interior_maximal (fun z hz => Or.inr ⟨hz.1, le_of_lt hz.2⟩) hopen ⟨hyV.1, hlt⟩

/-- A preconnected set meeting the interior of `S` and the complement of `S` meets its frontier. -/
theorem IsPreconnected.inter_frontier_nonempty' {S C : Set E3} (hC : IsPreconnected C) {x y : E3}
    (hx : x ∈ C) (hxi : x ∈ interior S) (hy : y ∈ C) (hyS : y ∉ S) : (C ∩ frontier S).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hne
  have hsub : C ⊆ interior S ∪ (closure S)ᶜ := by
    intro z hz
    by_cases hzi : z ∈ interior S
    · exact Or.inl hzi
    · exact Or.inr fun hzc => hne z ⟨hz, hzc, hzi⟩
  have hdisj : Disjoint (interior S) (closure S)ᶜ :=
    disjoint_compl_right_iff_subset.2 interior_subset_closure
  have hCS := hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj
    hsub ⟨x, hx, hxi⟩
  exact hyS (interior_subset (hCS hy))

/-- A connected set from a core point to a point outside `inside t` meets the leaf at `t`. -/
theorem exists_leaf_of_isPreconnected (h : IsAngularFilling U Γ B p s I) {t : ℝ} (ht : t ∈ I)
    {C : Set E3} (hC : IsPreconnected C) {x y : E3} (hx : x ∈ C) (hxΓ : x ∈ Γ) (hy : y ∈ C)
    (hyt : y ∉ inside U Γ s t) : ∃ z ∈ C, z ∈ leaf (U \ Γ) s t := by
  obtain ⟨z, hzC, hzf⟩ :=
    IsPreconnected.inter_frontier_nonempty' hC hx ((h.enclosed t ht).2 hxΓ) hy hyt
  exact ⟨z, hzC, frontier_inside_subset h ht hzf⟩

/-- A compact set off the core misses `inside t` for every sufficiently small `t ∈ I`. -/
theorem eventually_disjoint_inside (h : IsAngularFilling U Γ B p s I) {Kc : Set E3}
    (hK : IsCompact Kc) (hKΓ : Disjoint Kc Γ) :
    ∃ t ∈ I, ∀ t' ∈ I, t' ≤ t → Disjoint Kc (inside U Γ s t') := by
  obtain ⟨t, ht, hsub⟩ := h.shrinking Kcᶜ hK.isClosed.isOpen_compl
    (subset_compl_iff_disjoint_right.2 hKΓ.symm)
  refine ⟨t, ht, fun t' _ htt' => ?_⟩
  exact (subset_compl_iff_disjoint_right.1 ((inside_mono htt').trans hsub)).symm

/-- The core has dense complement: it is the range of a C¹ curve in three dimensions. -/
theorem dense_compl_core (h : IsAngularFilling U Γ B p s I) : Dense Γᶜ := by
  obtain ⟨-, γ, L, hγ, hrange, -⟩ := h.axis
  rw [← hrange]
  refine (hγ.contDiff.differentiable one_ne_zero).dense_compl_range_of_finrank_lt_finrank ?_
  rw [Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
  norm_num

/-- Every core point is a limit of points of every sufficiently small leaf. -/
theorem exists_leaf_near (h : IsAngularFilling U Γ B p s I) {x : E3} (hx : x ∈ Γ) {ε : ℝ}
    (hε : 0 < ε) : ∃ t ∈ I, ∀ t' ∈ I, t' ≤ t → ∃ z ∈ leaf (U \ Γ) s t', dist z x < ε := by
  obtain ⟨y, hyb, hyΓ⟩ :=
    (dense_compl_core h).inter_open_nonempty (Metric.ball x ε) Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hε⟩
  obtain ⟨t, ht, hdisj⟩ := eventually_disjoint_inside h (isCompact_singleton (x := y))
    (disjoint_singleton_left.2 hyΓ)
  refine ⟨t, ht, fun t' ht' htt' => ?_⟩
  have hyt : y ∉ inside U Γ s t' := disjoint_singleton_left.1 (hdisj t' ht' htt')
  obtain ⟨z, hzb, hz⟩ := exists_leaf_of_isPreconnected h ht' (convex_ball x ε).isPreconnected
    (Metric.mem_ball_self hε) hx hyb hyt
  exact ⟨z, hz, hzb⟩

/-- The segment `r ↦ x + r v`, `r ∈ [0, r₀]`, from a core point to a point outside `inside t`
meets the leaf at `t` strictly inside. -/
theorem exists_leaf_on_ray (h : IsAngularFilling U Γ B p s I) {t : ℝ} (ht : t ∈ I) {x v : E3}
    (hx : x ∈ Γ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hout : x + r₀ • v ∉ inside U Γ s t) :
    ∃ r ∈ Ioo 0 r₀, x + r • v ∈ leaf (U \ Γ) s t := by
  have hC : IsPreconnected ((fun r : ℝ => x + r • v) '' Icc 0 r₀) :=
    isPreconnected_Icc.image _ (by fun_prop)
  obtain ⟨z, ⟨r, hr, rfl⟩, hz⟩ := exists_leaf_of_isPreconnected h ht hC
    ⟨0, left_mem_Icc.2 hr₀, by simp⟩ hx ⟨r₀, right_mem_Icc.2 hr₀, rfl⟩ hout
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hz⟩
  · rintro rfl
    exact leaf_disjoint_core hz (by simpa using hx)
  · rintro rfl
    exact hout (leaf_subset_inside hz)

/-- Two rays: both rays of a line through a core point meet every sufficiently small leaf, before
two given points off the core. -/
theorem two_rays (h : IsAngularFilling U Γ B p s I) {x v : E3} (hx : x ∈ Γ) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hp : x + r₀ • v ∉ Γ) (hm : x - r₀ • v ∉ Γ) :
    ∃ t ∈ I, ∀ t' ∈ I, t' ≤ t →
      (∃ r ∈ Ioo 0 r₀, x + r • v ∈ leaf (U \ Γ) s t') ∧
        ∃ r ∈ Ioo 0 r₀, x - r • v ∈ leaf (U \ Γ) s t' := by
  have hK : IsCompact ({x + r₀ • v, x - r₀ • v} : Set E3) :=
    (Set.toFinite _).isCompact
  have hKΓ : Disjoint ({x + r₀ • v, x - r₀ • v} : Set E3) Γ := by
    rw [disjoint_iff_forall_ne]
    rintro a (rfl | rfl) b hb rfl
    · exact hp hb
    · exact hm hb
  obtain ⟨t, ht, hdisj⟩ := eventually_disjoint_inside h hK hKΓ
  refine ⟨t, ht, fun t' ht' htt' => ⟨?_, ?_⟩⟩
  · exact exists_leaf_on_ray h ht' hx hr₀ fun hin =>
      disjoint_left.1 (hdisj t' ht' htt') (by simp) hin
  · obtain ⟨r, hr, hz⟩ := exists_leaf_on_ray h ht' (v := -v) hx hr₀ fun hin =>
      disjoint_left.1 (hdisj t' ht' htt') (by simp [sub_eq_add_neg]) hin
    exact ⟨r, hr, by simpa [sub_eq_add_neg] using hz⟩

/-- Opposite rays: a function constant on the core and on each sufficiently small leaf has zero
differential at each core point where it is differentiable. -/
theorem fderiv_eq_zero_of_leafwise (h : IsAngularFilling U Γ B p s I) {f : E3 → ℝ} {c t₁ : ℝ}
    (ht₁ : t₁ ∈ I) (hΓ : ∀ y ∈ Γ, f y = c)
    (hleaf : ∀ t ∈ I, t ≤ t₁ → ∀ y ∈ leaf (U \ Γ) s t, ∀ z ∈ leaf (U \ Γ) s t, f y = f z)
    {x : E3} (hx : x ∈ Γ) (hf : DifferentiableAt ℝ f x) : fderiv ℝ f x = 0 := by
  ext1 v
  rw [show (0 : E3 →L[ℝ] ℝ) v = 0 from rfl]
  by_contra hd
  set d := fderiv ℝ f x v with hd_def
  have hfx : f x = c := hΓ x hx
  -- the derivative along the line
  have hline : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hφ : HasDerivAt (fun r : ℝ => f (x + r • v)) d 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hslope := hasDerivAt_iff_tendsto_slope.1 hφ
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), 0 < d * slope (fun r : ℝ => f (x + r • v)) 0 r :=
    hslope.eventually ((continuous_const.mul continuous_id).isOpen_preimage _ isOpen_Ioi |>.mem_nhds
      (show d ∈ (fun y => d * y) ⁻¹' Ioi 0 from mul_self_pos.2 hd))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεr⟩ := hev
  -- sign of `f - c` on both rays
  have hsign : ∀ r : ℝ, r ≠ 0 → |r| < ε → 0 < d * ((f (x + r • v) - c) / r) := by
    intro r hr hrε
    have := hεr (by simpa [Real.dist_eq] using hrε) hr
    simpa [slope_def_field, hfx] using this
  have hr₀ : 0 < ε / 2 := half_pos hε
  have hr₀ε : |ε / 2| < ε := by rw [abs_of_pos hr₀]; linarith
  have hneg : |-(ε / 2)| < ε := by rw [abs_neg]; exact hr₀ε
  have hpΓ : x + (ε / 2) • v ∉ Γ := by
    intro hin
    have := hsign (ε / 2) hr₀.ne' hr₀ε
    rw [hΓ _ hin, sub_self, zero_div, mul_zero] at this
    exact lt_irrefl _ this
  have hmΓ : x - (ε / 2) • v ∉ Γ := by
    intro hin
    have := hsign (-(ε / 2)) (neg_ne_zero.2 hr₀.ne') hneg
    rw [neg_smul, ← sub_eq_add_neg, hΓ _ hin, sub_self, zero_div, mul_zero] at this
    exact lt_irrefl _ this
  obtain ⟨t, ht, hrays⟩ := two_rays h hx hr₀.le hpΓ hmΓ
  have ht' : min t t₁ ∈ I := by
    rcases min_choice t t₁ with hm | hm <;> rw [hm]
    · exact ht
    · exact ht₁
  obtain ⟨⟨r₁, hr₁, hz₁⟩, ⟨r₂, hr₂, hz₂⟩⟩ := hrays _ ht' (min_le_left _ _)
  have heq := hleaf _ ht' (min_le_right _ _) _ hz₁ _ hz₂
  have h₁ := hsign r₁ hr₁.1.ne' (by rw [abs_of_pos hr₁.1]; linarith [hr₁.2])
  have h₂ := hsign (-r₂) (neg_ne_zero.2 hr₂.1.ne') (by rw [abs_neg, abs_of_pos hr₂.1]; linarith [hr₂.2])
  rw [neg_smul, ← sub_eq_add_neg, ← heq] at h₂
  have hA : 0 < d * (f (x + r₁ • v) - c) := by
    have := mul_pos h₁ hr₁.1
    rwa [mul_assoc, div_mul_cancel₀ _ hr₁.1.ne'] at this
  have hB : 0 < d * (f (x + r₁ • v) - c) * (-1) := by
    have := mul_pos h₂ hr₂.1
    have hr2 : r₂ ≠ 0 := hr₂.1.ne'
    have e : d * ((f (x + r₁ • v) - c) / -r₂) * r₂ = d * (f (x + r₁ • v) - c) * (-1) := by
      field_simp
    rwa [e] at this
  linarith

end Axial

end QS
