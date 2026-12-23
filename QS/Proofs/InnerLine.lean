module

public import QS.Proofs.Innermost
public import QS.Proofs.OpenLineFlow
public import QS.Proofs.ClosedData
public import QS.Lib.HypersurfaceSeparation
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # The innermost set is one field line (step C4.5)

The innermost set `G` is a union of closed field lines. Suppose that near
a point `x` of each of them `G` is described in a flow box by an analytic
arc `k` transverse to the field: the points of `G` near `x` are those on
the lines through the points of `k` in `G` (`Slice`). By step C3.4 either
the arc lies in `G`, and `G` is a surface near `x`, or `x` is the only
point of the arc in `G`, and `G` is the line through `x` near `x`. If the
first case held at every point, `G` would be a compact surface and would
disconnect the solid (step C2.1), against step C3.2. So the second case
occurs for some line `L`. Then `L` is open and closed in the connected set
`G`, so `G = L`.

Here the flow of `B` itself is used.
-/

@[expose] public section

namespace QS.Inner

open Set Filter Topology SmoothFlow

variable {U Γ G L : Set E3} {B : E3 → E3} {p s m : E3 → ℝ} {D : ℕ → Set E3}
    {φ : ℝ × E3 → E3} {x y : E3}

/-- The field `B` has a complete analytic flow on the solid. -/
theorem magnetic_flow (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U) :
    ∃ φ, AnalyticFlow B U φ := by
  refine OpenLine.exists_flow h ha fun x hx => ?_
  rw [fderiv_eq_inner_gradient, real_inner_comm, h.label.tangent _ hx]

/-- A closed field line is the trajectory of each of its points. -/
theorem orbit (h : AnalyticFlow B U φ) (hl : IsMagneticAxis U L B) (hx : x ∈ L) :
    range (fun t => φ (t,x)) = L := by
  obtain ⟨hu, γ, a, hc, rfl, hd⟩ := hl
  obtain ⟨r, rfl⟩ := hx
  have he (t : ℝ) : φ (t,γ r) = γ (t+r) := by
    refine h.unique (hu (mem_range_self r)) (γ := fun u => γ (u+r))
      (fun u => hu (mem_range_self _)) (fun u => ?_) (by simp) t
    rw [← hd]
    exact ((hc.contDiff.differentiable one_ne_zero (u+r)).hasDerivAt).comp_add_const u r
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t+r, (he t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t-r, (he _).trans (by rw [sub_add_cancel])⟩

/-- A function with `B · ∇m = 0` is constant on trajectories. -/
theorem orbit_const (h : AnalyticFlow B U φ) (hm : AnalyticOnNhd ℝ m U)
    (ht : ∀ z ∈ U, inner ℝ (B z) (gradient m z) = 0)
    (hx : x ∈ U) (t : ℝ) : m (φ (t,x)) = m x := by
  refine h.first_integral (fun z hz => (hm z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) hx t
  rw [fderiv_eq_inner_gradient, real_inner_comm, ht _ hz]

/-- The innermost set is invariant under the flow. -/
theorem Core.flow (g : Core U m G D) (h : AnalyticFlow B U φ) (hm : AnalyticOnNhd ℝ m U)
    (ht : ∀ z ∈ U, inner ℝ (B z) (gradient m z) = 0)
    (hx : x ∈ G) (t : ℝ) : φ (t,x) ∈ G := by
  have hxU := g.sub hx
  have hc : Continuous (fun t => φ (t,x)) := continuous_iff_continuousAt.mpr fun r =>
    (h.deriv hxU r).continuousAt
  refine g.capture (isPreconnected_range hc) ⟨x, ⟨0, h.zero hxU⟩, hx⟩ ?_ (mem_range_self t)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact (orbit_const h hm ht hxU a).trans (orbit_const h hm ht hxU b).symm

/-- A closed field line that meets the innermost set lies in it. -/
theorem Core.line (g : Core U m G D) (h : AnalyticFlow B U φ) (hm : AnalyticOnNhd ℝ m U)
    (ht : ∀ z ∈ U, inner ℝ (B z) (gradient m z) = 0)
    (hl : IsMagneticAxis U L B) (hx : x ∈ G) (hxl : x ∈ L) : L ⊆ G := by
  rw [← orbit h hl hxl]
  rintro _ ⟨t, rfl⟩
  exact g.flow h hm ht hx t

/-- The parameter space of a chart of three-space. -/
abbrev Space := ℝ × ℝ × ℝ

/-- `G` is a coordinate plane near `x` in some chart: the hypothesis of step C2.1. -/
def Plane (G : Set E3) (x : E3) : Prop :=
  ∃ e : OpenPartialHomeomorph E3 Space,
    x ∈ e.source ∧ ∀ z ∈ e.source, z ∈ G ↔ (e z).1 = 0

/-- The local description of `G` near a point `x` of the line `L` (step
C4.4): a chart `e` with `e 0 = x`, whose third coordinate runs along `L`,
and an analytic arc `k` through `x` such that `e z ∈ G` exactly when the
first coordinate vanishes and the point `k z₂` of the arc is in `G`.
Moreover the arc lies in `G`, or the statement `P` holds. -/
def Slice (G L : Set E3) (x : E3) (P : Prop) : Prop :=
  ∃ (e : OpenPartialHomeomorph Space E3) (k : ℝ → E3),
    0 ∈ e.source ∧ e 0 = x ∧ AnalyticAt ℝ k 0 ∧ k 0 = x ∧
    (∀ᶠ z in 𝓝 (0 : Space), e z ∈ G ↔ z.1 = 0 ∧ k z.2.1 ∈ G) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), e (0,0,t) ∈ L) ∧ (P ∨ ∀ᶠ r in 𝓝 0, k r ∈ G)

/-- With a slice at `x`, either `G` is a coordinate plane near `x`, or `P`
holds and `G` coincides with the line near `x`. -/
theorem Core.slice_cases (g : Core U m G D) (hx : x ∈ G) (hm : AnalyticAt ℝ m x)
    {P : Prop} (hs : Slice G L x P) :
    Plane G x ∨ (P ∧ ∀ᶠ z in 𝓝 x, z ∈ G → z ∈ L) := by
  obtain ⟨e, k, he, h0, hk, hk0, hg, hl, hp⟩ := hs
  have hx' : x ∈ e.target := h0 ▸ e.map_source he
  have hinv : e.symm x = 0 := h0 ▸ e.left_inv he
  have ht : Tendsto e.symm (𝓝 x) (𝓝 0) := hinv ▸ e.symm.continuousAt hx'
  have pull : ∀ᶠ z in 𝓝 x, z ∈ G ↔ (e.symm z).1 = 0 ∧ k (e.symm z).2.1 ∈ G := by
    filter_upwards [e.open_target.mem_nhds hx', ht.eventually hg] with z hz hz'
    rwa [e.right_inv hz] at hz'
  by_cases ha : ∀ᶠ r in 𝓝 0, k r ∈ G
  · left
    obtain ⟨V, hV, ho, hxV⟩ := mem_nhds_iff.mp (pull.and (ht.snd_nhds.fst_nhds.eventually ha))
    refine ⟨e.symm.restrOpen V ho, ⟨hx', hxV⟩, fun z hz => ?_⟩
    have H := hV hz.2
    exact H.1.trans (and_iff_left H.2)
  · have hn := (g.arc hk (hk0.symm ▸ hx) (hk0.symm ▸ hm)).resolve_left ha
    refine .inr ⟨hp.resolve_right ha, ?_⟩
    filter_upwards [e.open_target.mem_nhds hx', pull,
      ht.snd_nhds.fst_nhds.eventually (eventually_nhdsWithin_iff.mp hn), ht.snd_nhds.snd_nhds.eventually hl]
      with z hz hz' hne hL hzg
    obtain ⟨hq, hr⟩ := hz'.mp hzg
    have hr0 : (e.symm z).2.1 = 0 := by_contra fun hh => hne hh hr
    have heq : ((0,0,(e.symm z).2.2) : Space) = e.symm z :=
      Prod.ext hq.symm (Prod.ext hr0.symm rfl)
    rw [heq, e.right_inv hz] at hL
    exact hL

/-- If `G` coincides with a closed line near one of its points, then `G` is that line. -/
theorem Core.isolated (g : Core U m G D) (h : AnalyticFlow B U φ) (hm : AnalyticOnNhd ℝ m U)
    (ht : ∀ z ∈ U, inner ℝ (B z) (gradient m z) = 0)
    (hl : IsMagneticAxis U L B) (hx : x ∈ G) (hxl : x ∈ L)
    (hloc : ∀ᶠ z in 𝓝 x, z ∈ G → z ∈ L) : G = L := by
  have hlG := g.line h hm ht hl hx hxl
  have cl : IsClosed L := by
    obtain ⟨-, γ, a, hc, rfl, -⟩ := hl
    exact (hc.periodic.compact_of_continuous hc.period_pos.ne' hc.contDiff.continuous).isClosed
  refine Subset.antisymm (stay g.conn.2 cl ⟨x, hx, hxl⟩ ?_) hlG
  intro y hy hyl
  obtain ⟨t, ht'⟩ := (show x ∈ range (fun r => φ (r,y)) from (orbit h hl hyl).symm ▸ hxl)
  change φ (t,y) = x at ht'
  have hc : ContinuousAt (fun z => φ (t,z)) y :=
    (h.analytic (g.sub hy) t).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  filter_upwards [hc.eventually (show ∀ᶠ z in 𝓝 (φ (t,y)), z ∈ G → z ∈ L by rwa [ht'])]
    with z hz hzG
  have H := hz (g.flow h hm ht hzG t)
  rw [← orbit h hl H]
  exact ⟨-t, by dsimp only; rw [← h.add (g.sub hzG), neg_add_cancel, h.zero (g.sub hzG)]⟩

/-- Step C4.5. If every point of `G` has a slice, then `G` is a single
closed field line, and the statement `P` holds for it: a surface would
disconnect the solid. -/
theorem Core.single (g : Core U m G D) (h : AnalyticFlow B U φ) (hm : AnalyticOnNhd ℝ m U)
    (ht : ∀ z ∈ U, inner ℝ (B z) (gradient m z) = 0)
    {P : Set E3 → Prop}
    (hs : ∀ x ∈ G, ∃ L, IsMagneticAxis U L B ∧ x ∈ L ∧ Slice G L x (P L)) :
    IsMagneticAxis U G B ∧ P G := by
  by_contra hn
  refine Hypersurface.disconnects (E := ℝ × ℝ) g.compact g.conn.1 ?_ h.isOpen g.sub g.outside
  intro x hx
  obtain ⟨L, hl, hxl, hsl⟩ := hs x hx
  refine (g.slice_cases hx (hm x (g.sub hx)) hsl).resolve_right fun ⟨hp, hloc⟩ => hn ?_
  rw [g.isolated h hm ht hl hx hxl hloc]
  exact ⟨hl, hp⟩

end QS.Inner
