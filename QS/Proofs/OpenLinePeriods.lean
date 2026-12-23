module

public import QS.Proofs.OpenLineFlow
import QS.Lib.Vector3
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Persistent periods (step B2)

A return time `t > 0` of a point `x` is persistent if it extends to an
analytic function `T` near `x` with `Φ_{T(y)}(y) = y`. Near any return
`Φ_t x = x` the scalar equation `(Φ_τ y - y) · B(x) = 0` has a unique
analytic solution `τ = T(y)`, a candidate period. So a positive limit of
persistent periods is persistent, by the identity theorem. If all points of
an open set return, some point has a persistent period: by Baire's theorem
the returns within one short time window are dense in an open subset, and
there the candidate is a period.
-/

@[expose] public section

namespace QS.OpenLine

open Set Filter Topology SmoothFlow Metric
open scoped ContDiff

variable {U : Set E3} {B : E3 → E3} {φ : ℝ × E3 → E3} {x : E3} {t : ℝ}

/-- The return time `t > 0` of `x` is persistent: there is an analytic
function `T` near `x` with `T x = t` and `Φ_{T(y)}(y) = y` for all nearby `y`. -/
def Persistent (φ : ℝ × E3 → E3) (x : E3) (t : ℝ) : Prop :=
  0 < t ∧ ∃ T : E3 → ℝ, AnalyticAt ℝ T x ∧ T x = t ∧ ∀ᶠ y in 𝓝 x, φ (T y, y) = y

/-- A persistent period is a return time. -/
theorem Persistent.returns (hp : Persistent φ x t) : φ (t, x) = x := by
  obtain ⟨-, T, -, rfl, hT⟩ := hp
  exact hT.self_of_nhds

/-- The function `T` gives persistent periods at all nearby points. -/
theorem Persistent.branch (hp : Persistent φ x t) :
    ∃ T : E3 → ℝ, AnalyticAt ℝ T x ∧ T x = t ∧ ∀ᶠ y in 𝓝 x, Persistent φ y (T y) := by
  obtain ⟨ht, T, ha, rfl, he⟩ := hp
  refine ⟨T, ha, rfl, ?_⟩
  filter_upwards [ha.eventually_analyticAt, ha.continuousAt.eventually (lt_mem_nhds ht),
    eventually_eventually_nhds.mpr he] with y hy hty hey
  exact ⟨hty, T, hy, rfl, hey⟩

/-- Near a return `Φ_t x = x` there is an analytic function `T` with `T x = t`
such that every nearby return `Φ_τ y = y` has `τ = T y`. -/
theorem period_candidate (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (hn : B x ≠ 0)
    (hr : φ (t, x) = x) :
    ∃ T : E3 → ℝ, AnalyticAt ℝ T x ∧ T x = t ∧
      ∀ᶠ z in 𝓝 (t, x), φ z = z.2 → T z.2 = z.1 := by
  let L : E3 →L[ℝ] ℝ := innerSL ℝ (B x)
  let g (z : ℝ × E3) := L (φ z - z.2)
  let G (z : ℝ × E3) := (g z, z.2)
  have eg : G (t, x) = (0, x) := by simp [G, g, hr]
  have ha : AnalyticAt ℝ G (t, x) :=
    ((L.analyticAt _).comp ((hf.analytic hx t).sub analyticAt_snd)).prod analyticAt_snd
  have hd : fderiv ℝ g (t, x) (1, 0) = 1 := by
    have d := (hf.analytic hx t).differentiableAt.hasFDerivAt.sub
      (ContinuousLinearMap.snd ℝ ℝ E3).hasFDerivAt
    have hL : L (Y B x) = 1 := by
      rw [Y_eq_frame B (fun _ => 0)]
      exact JointBoozer.inner_frameField hn 1 0
    have d' : HasFDerivAt g _ (t, x) := L.hasFDerivAt.comp (t,x) d
    rw [d'.fderiv]
    simp [flow_deriv hf hx, hr, hL]
  have hg := (L.analyticAt _).comp ((hf.analytic hx t).sub analyticAt_snd)
  have d : HasFDerivAt G ((fderiv ℝ g (t,x)).prod (ContinuousLinearMap.snd ℝ ℝ E3)) (t,x) :=
    hg.differentiableAt.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ E3).hasFDerivAt
  have hs : Function.Surjective (fderiv ℝ G (t,x)) := by
    rw [d.fderiv]
    rintro ⟨u, v⟩
    refine ⟨(u - fderiv ℝ g (t,x) (0,v)) • ((1 : ℝ), (0 : E3)) + (0,v), ?_⟩
    rw [map_add, map_smul]
    simp [hd]
  let e := (LinearEquiv.ofBijective (fderiv ℝ G (t, x)).toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs, hs⟩).toContinuousLinearEquiv
  have hdG : HasStrictFDerivAt G (e : ℝ × E3 →L[ℝ] ℝ × E3) (t,x) := ha.hasStrictFDerivAt
  let H := hdG.localInverse G e (t,x)
  have hi : AnalyticAt ℝ H (G (t,x)) :=
    (hdG.toOpenPartialHomeomorph G).analyticAt_symm' hdG.mem_toOpenPartialHomeomorph_source ha hdG.hasFDerivAt.fderiv
  have hleft : ∀ᶠ z in 𝓝 (t,x), H (G z) = z := hdG.eventually_left_inverse
  refine ⟨fun y => (H (0,y)).1, analyticAt_fst.comp (hi.comp_of_eq
    (analyticAt_const.prod analyticAt_id) eg.symm), ?_, ?_⟩
  · change (H (0,x)).1 = t
    rw [← eg, hleft.self_of_nhds]
  · filter_upwards [hleft] with z hz h
    have eq : G z = (0, z.2) := by simp [G, g, h]
    rw [← eq, hz]

private theorem residual_analytic (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U)
    {T : E3 → ℝ} (ha : AnalyticAt ℝ T x) :
    AnalyticAt ℝ (fun y => φ (T y, y) - y) x :=
  ((hf.analytic hx (T x)).comp_of_eq (ha.prod analyticAt_id) rfl).sub analyticAt_id

/-- A positive limit of persistent periods at points tending to `x` is a persistent period of `x`. -/
theorem persistent_closed (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (hn : B x ≠ 0)
    (ht : 0 < t) (hcl : (t, x) ∈ closure {z : ℝ × E3 | Persistent φ z.2 z.1}) :
    Persistent φ x t := by
  have hr : φ (t,x) = x := by
    by_contra hne
    obtain ⟨z, hz, he⟩ := mem_closure_iff_nhds.mp hcl _
      (((hf.analytic hx t).continuousAt.sub continuousAt_snd).eventually_ne (sub_ne_zero.mpr hne))
    exact hz (sub_eq_zero.mpr (Persistent.returns he))
  obtain ⟨T, ha, hT, he⟩ := period_candidate hf hx hn hr
  have hg := residual_analytic hf hx ha
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  have hg' : AnalyticOnNhd ℝ (fun y => φ (T y, y) - y) (ball x ε) := fun _ h => hb h
  obtain ⟨⟨r,y⟩, ⟨he', hy⟩, hp⟩ := mem_closure_iff_nhds.mp hcl _
    (inter_mem (eventually_eventually_nhds.mpr he) (continuousAt_snd.preimage_mem_nhds (ball_mem_nhds x hε)))
  obtain ⟨-, S, hS, hSy, hs⟩ := hp
  have hv : Tendsto (fun u => (S u,u)) (𝓝 y) (𝓝 (r,y)) := by
    simpa [hSy] using hS.continuousAt.tendsto.prodMk_nhds (continuousAt_id (x := y)).tendsto
  refine ⟨ht, T, ha, hT, ?_⟩
  have hz : (fun y => φ (T y, y) - y) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hv.eventually he', hs] with u hu hur
    rw [show T u = S u from hu hur, hur, sub_self]
    rfl
  have H := hg'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball x ε).isPreconnected hy hz
  filter_upwards [ball_mem_nhds x hε] with z hz
  exact sub_eq_zero.mp (H hz)

/-- Step B2. If every point of a nonempty open set returns, some point of
it has a persistent period. A countable base of time windows replaces any
bound or semicontinuity of the least period. -/
theorem persistent_start (hf : AnalyticFlow (Y B) U φ) (hn : ∀ x ∈ U, B x ≠ 0)
    {O : Set E3} (ho : IsOpen O) (hoU : O ⊆ U) (hne : O.Nonempty)
    (hper : ∀ x ∈ O, ∃ t > 0, φ (t,x) = x) :
    ∃ x ∈ O, ∃ t, Persistent φ x t := by
  let A (q : ℚ × ℚ) := {y | ∃ u ∈ Ioo (q.1 : ℝ) (q.2 : ℝ), φ (u,y) = y}
  have hd : Dense (⋂ q, (frontier (closure (A q)))ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl) fun _ =>
      interior_eq_empty_iff_dense_compl.mp (interior_frontier isClosed_closure)
  obtain ⟨x, hgen, hx⟩ := hd.exists_mem_open ho hne
  obtain ⟨t, ht, hr⟩ := hper x hx
  obtain ⟨T, ha, he, hT⟩ := period_candidate hf (hoU hx) (hn x (hoU hx)) hr
  refine ⟨x, hx, t, ht, T, ha, he, ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (sub_lt_self t hε)
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
  have hax : x ∈ A (a,b) := ⟨t, ⟨ha₂, hb₁⟩, hr⟩
  have hn' := mem_iInter.mp hgen (a,b)
  rw [mem_compl_iff, isClosed_closure.frontier_eq, Set.mem_sdiff] at hn'
  have hnear : closure (A (a,b)) ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp (by by_contra hn; exact hn' ⟨subset_closure hax, hn⟩)
  have hres := residual_analytic hf (hoU hx) ha
  filter_upwards [hnear, hres.eventually_continuousAt, ball_mem_nhds x hε] with y hy hc hdist
  by_contra hne'
  obtain ⟨z, ⟨hz, hz'⟩, u, hu, hur⟩ := mem_closure_iff_nhds.mp hy _
    (inter_mem (hc.eventually_ne (sub_ne_zero.mpr hne')) (isOpen_ball.mem_nhds hdist))
  have hz'' : (u,z) ∈ ball (t,x) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨⟨by linarith [show (a : ℝ) < u from hu.1],
      by linarith [show u < (b : ℝ) from hu.2]⟩, hz'⟩
  have eq : T z = u := hb hz'' hur
  exact hz (sub_eq_zero.mpr (by rw [eq, hur]))

end QS.OpenLine
