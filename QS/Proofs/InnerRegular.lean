module

public import QS.Proofs.InnerBox
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

/-! # Charts along a regular level (step C2.3)

Near a point where `∇m ≠ 0` there is an analytic chart whose first
coordinate is `m - t`. So a regular level is a coordinate plane near each
of its points, small neighbourhoods are cut by it into two connected
sides, and each connected component of a compact regular level is a
regular leaf.
-/

public section

namespace QS.Inner

open Set Filter Topology Metric Analytic JointBoozer
open scoped ContDiff

variable {U V C : Set E3} {m : E3 → ℝ} {x : E3} {t : ℝ}

/-- Near a point with `∇m ≠ 0` there is a chart of space whose first
coordinate is `m - t`. -/
theorem level_chart (hm : AnalyticAt ℝ m x) (hr : gradient m x ≠ 0) (t : ℝ) :
    ∃ e : OpenPartialHomeomorph E3 Space, x ∈ e.source ∧ ∀ y, (e y).1 = m y - t := by
  let L := (fderiv ℝ m x).toLinearMap
  let K := LinearMap.ker L
  have hd : Module.finrank ℝ K = Module.finrank ℝ (ℝ × ℝ) := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from label_surj hr)] at h
    change Module.finrank ℝ (⊤ : Submodule ℝ ℝ) + Module.finrank ℝ K = Module.finrank ℝ E3 at h
    simp [E3, Module.finrank_prod] at h ⊢
    omega
  let A := LinearEquiv.ofFinrankEq K (ℝ × ℝ) hd
  obtain ⟨p,hp⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  let π := (A.toLinearMap.comp p).toContinuousLinearMap
  let F y := (m y - t, π y)
  have he : AnalyticAt ℝ F x := (hm.sub analyticAt_const).prod (π.analyticAt x)
  have hi (z) (hz : fderiv ℝ F x z = 0) : z = 0 := by
    have hf := (hm.differentiableAt.hasFDerivAt.sub_const t).prodMk π.hasFDerivAt
    have hf' : fderiv ℝ F x = (fderiv ℝ m x).prod π := hf.fderiv
    rw [hf'] at hz
    let w : K := ⟨z, show L z = 0 from congrArg Prod.fst hz⟩
    have hw : π z = A w := congrArg A (LinearMap.congr_fun hp w)
    have hw0 : A w = 0 := hw.symm.trans (congrArg Prod.snd hz)
    exact congrArg Subtype.val (A.injective (hw0.trans (map_zero A).symm))
  obtain ⟨e, ee, hx, -⟩ := inverse he (by simp [E3, Module.finrank_prod]) hi
  exact ⟨e,hx,fun y => congrArg Prod.fst (congrFun ee y)⟩

/-- A regular leaf is a coordinate plane near each of its points. -/
theorem Regular.plane (h : Regular U m C) (hm : AnalyticOnNhd ℝ m U) (hx : x ∈ C) :
    Plane C x := by
  obtain ⟨V,t,ho,hu,hr,rfl⟩ := h.level
  obtain ⟨e,he,eq⟩ := level_chart (hm x (hu hx.1)) (hr _ hx.1) t
  exact ⟨e.restrOpen V ho, ⟨he,hx.1⟩, fun y hy => by
    simp only [leaf, mem_ofPred_eq, hy.2, true_and, OpenPartialHomeomorph.coe_restrOpen, eq, sub_eq_zero]⟩

/-- Arbitrarily small neighbourhoods of a regular point have connected
parts on which `m - t` satisfies a convex condition, such as one side of
the level. -/
theorem section_near (hm : AnalyticAt ℝ m x) (hr : gradient m x ≠ 0)
    {V : Set E3} (hv : V ∈ 𝓝 x) (t : ℝ) {P : ℝ → Prop}
    (hc : Convex ℝ {z : Space | P z.1}) :
    ∃ W ∈ 𝓝 x, W ⊆ V ∧ IsPreconnected {y ∈ W | P (m y - t)} := by
  obtain ⟨e, he, eq⟩ := level_chart hm hr t
  have hv' : e.symm ⁻¹' V ∈ 𝓝 (e x) :=
    e.symm.continuousAt (e.map_source he) (by rwa [e.left_inv he])
  obtain ⟨r, hr', sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source he)) hv')
  refine ⟨e.source ∩ e ⁻¹' ball (e x) r, inter_mem (e.open_source.mem_nhds he)
    (e.continuousAt he (ball_mem_nhds _ hr')), ?_, ?_⟩
  · rintro y ⟨hy,hb⟩
    simpa only [mem_preimage, e.left_inv hy] using (sub hb).2
  have hi := ((convex_ball (e x) r).inter hc).isPreconnected.image e.symm
    (e.symm.continuousOn.mono fun _ h => (sub h.1).1)
  convert hi using 1
  ext y
  constructor
  · rintro ⟨⟨hy,hb⟩,hp⟩
    exact ⟨e y, ⟨hb, show P (e y).1 by rwa [eq]⟩, e.left_inv hy⟩
  · rintro ⟨z, ⟨hb,hp⟩, rfl⟩
    have hz := (sub hb).1
    exact ⟨⟨e.map_target hz, by rwa [mem_preimage, e.right_inv hz]⟩, by
      rwa [← eq, e.right_inv hz]⟩

/-- The first coordinate is linear. -/
theorem lin_fst : IsLinearMap ℝ (fun z : Space => z.1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Step C2.3. Each connected component of a compact level on which
`∇m ≠ 0` is a regular leaf. -/
theorem component (hm : AnalyticOnNhd ℝ m U) (ho : IsOpen V) (hu : V ⊆ U)
    (hk : IsCompact (leaf V m t)) (hr : ∀ y ∈ leaf V m t, gradient m y ≠ 0)
    (hx : x ∈ leaf V m t) : Regular U m (connectedComponentIn (leaf V m t) x) := by
  let L := leaf V m t
  let C := connectedComponentIn L x
  have hc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have sub : C ⊆ L := connectedComponentIn_subset _ _
  have closed : IsClosed C := isClosed_of_closure_subset
    (hc.closure.subset_connectedComponentIn (subset_closure hxC)
      (closure_minimal sub hk.isClosed))
  refine ⟨hk.of_isClosed_subset closed sub, ⟨⟨x,hxC⟩,hc⟩, ?_⟩
  let W := {y ∈ V | gradient m y ≠ 0 ∧ (m y = t → y ∈ C)}
  refine ⟨interior W, t, isOpen_interior, fun y hy => hu (interior_subset hy).1,
    fun y hy => (interior_subset hy).2.1, ?_⟩
  ext y
  constructor
  · intro hy
    have hy' := sub hy
    have hay := hm y (hu hy'.1)
    have hg := (contDiffAt_gradient (n := ω) hay.contDiffAt).continuousAt
    obtain ⟨N,hn,ns,conn⟩ := section_near hay (hr _ hy') (ho.mem_nhds hy'.1) t
      (P := fun r => r = 0) (convex_hyperplane lin_fst 0)
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_,hy'.2⟩
    filter_upwards [hn, hg.eventually_ne (hr _ hy')] with z hz hz'
    refine ⟨ns hz, hz', fun ht => ?_⟩
    unfold C L
    rw [connectedComponentIn_eq hy]
    exact conn.subset_connectedComponentIn (F := leaf V m t) (x := y)
      ⟨mem_of_mem_nhds hn, sub_eq_zero.mpr hy'.2⟩ (fun w hw => ⟨ns hw.1, sub_eq_zero.mp hw.2⟩)
      ⟨hz,sub_eq_zero.mpr ht⟩
  · exact fun hy => (interior_subset hy.1).2.2 hy.2

/-- Each side of a regular level accumulates at every point of the level. -/
theorem side_hits (hm : AnalyticAt ℝ m x) (hr : gradient m x ≠ 0)
    (he : m x = t) {a : ℝ} (ha : a ≠ 0) :
    ∃ᶠ y in 𝓝 x, 0 < a * (m y - t) := by
  intro hn
  have ne := hm.hasStrictFDerivAt.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (label_surj hr))
  rw [he] at ne
  have hh : ∀ᶠ r in 𝓝 t, ¬ 0 < a * (r - t) := by rwa [← ne, eventually_map]
  rcases ha.lt_or_gt with h | h
  · obtain ⟨r, hr, h'⟩ := ((hh.filter_mono (nhdsWithin_le_nhds (s := Iio t))).and
      self_mem_nhdsWithin).exists
    exact hr (mul_pos_of_neg_of_neg h (sub_neg.mpr h'))
  · obtain ⟨r, hr, h'⟩ := ((hh.filter_mono (nhdsWithin_le_nhds (s := Ioi t))).and
      self_mem_nhdsWithin).exists
    exact hr (mul_pos h (sub_pos.mpr h'))

end QS.Inner
