module

public import QS.Proofs.InnerBox
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # A line along which a field is trapped in the innermost set (step C4.4 (ii))

Let `Z` be an analytic field near a point `x` of `G`, orthogonal to `B`
and not zero at `x`, whose solutions cannot leave `G` forwards. An
integral curve of `Z` that touches `G` stays in `G` for later times, so `m`
is constant on it there, hence on the whole curve by analyticity, and the
curve lies in `G` for all times (step C3.4). In the flow box built on the
integral curves of `Z`, the points of `G` then lie on the integral curve
through `x`: otherwise `G`, a union of integral curves and field lines
with empty interior, would contain an open set. So there is a slice at `x`
whose arc lies in `G`.
-/

public section

namespace QS.Inner

open Set Filter Topology SmoothFlow

variable {U W G L : Set E3} {B Z : E3 → E3} {m : E3 → ℝ} {D : ℕ → Set E3}
    {φ : ℝ × E3 → E3} {x : E3}

/-- An analytic integral curve of a field that is trapped forwards in `G`
lies in `G` entirely if it meets `G`. -/
theorem Core.trapped_curve (g : Core U m G D) (hm : AnalyticOnNhd ℝ m U)
    (ht : Traps Z W G) (hw : W ⊆ U) {a b : ℝ} {k : ℝ → E3}
    (hk : AnalyticOnNhd ℝ k (Ioo a b))
    (hd : ∀ t ∈ Ioo a b, k t ∈ W ∧ HasDerivAt k (Z (k t)) t)
    {r : ℝ} (hr : r ∈ Ioo a b) (hg : k r ∈ G) :
    ∀ t ∈ Ioo a b, k t ∈ G := by
  obtain ⟨s, hrs, hsb⟩ := exists_between hr.2
  have sol : IsSolIcc Z W (s-r) (fun u => k (u+r)) := by
    intro u hu
    have h := hd (u+r) ⟨by linarith [hr.1, hu.1], by linarith [hu.2]⟩
    exact ⟨(h.2.comp_add_const u r).hasDerivWithinAt, h.1⟩
  have hc : ∀ᶠ t in 𝓝[>] r, (m ∘ k) t = m (k r) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hrs)] with t hrt hts
    have ht' := ht (by simpa using hg : k (0+r) ∈ G) sol (t-r)
      ⟨sub_nonneg.mpr (le_of_lt hrt), sub_le_sub_right (le_of_lt hts) r⟩
    rw [sub_add_cancel] at ht'
    exact g.const _ ht' _ hg
  have hmk : AnalyticOnNhd ℝ (m ∘ k) (Ioo a b) :=
    fun t h => (hm _ (hw (hd t h).1)).comp (hk t h)
  have he := hmk.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := m (k r))) isPreconnected_Ioo hr
    (hc.frequently.filter_mono (nhdsGT_le_nhdsNE r))
  have sub : k '' Ioo a b ⊆ G := by
    refine g.capture (isPreconnected_Ioo.image k hk.continuousOn)
      ⟨_, ⟨r, hr, rfl⟩, hg⟩ ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact (he hy).trans (he hz).symm
  exact fun t ht => sub ⟨t, ht, rfl⟩

/-- Step C4.4, case (ii). An analytic field `Z ≠ 0` orthogonal to `B` that
is trapped in `G` gives a slice at `x` whose arc, the integral curve of `Z`
through `x`, lies in `G`. -/
theorem Core.trapped_slice (g : Core U m G D) (h : AnalyticFlow B U φ)
    (hm : AnalyticOnNhd ℝ m U) (ht : ∀ z ∈ U, inner ℝ (B z) (gradient m z) = 0)
    (hl : IsMagneticAxis U L B) (hx : x ∈ G) (hxl : x ∈ L)
    (ho : IsOpen W) (hw : W ⊆ U) (hxW : x ∈ W) (hz : AnalyticOnNhd ℝ Z W)
    (trap : Traps Z W G) (hb : B x ≠ 0) (hn : Z x ≠ 0)
    (hperp : inner ℝ (B x) (Z x) = 0) (P : Prop) : Slice G L x P := by
  obtain ⟨ε, hε, δ, hδ, ζ, hζ, -⟩ := exists_local_flow ho hxW (hz _ hxW).contDiffAt
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have an := hζ.analyticOnNhd ho hz Metric.isOpen_ball h0
  let n := cross (B x) (Z x)
  let a := fun q : ℝ => x + q • n
  let R := fun z : ℝ × ℝ => ζ (z.2,a z.1)
  have ha : AnalyticAt ℝ a 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have a0 : a 0 = x := by simp [a]
  have hq : ∀ᶠ q in 𝓝 0, a q ∈ Metric.ball x δ :=
    ha.continuousAt.eventually (Metric.isOpen_ball.eventually_mem (by rw [a0]; exact Metric.mem_ball_self hδ))
  have he : R 0 = x := (hζ _ hq.self_of_nhds).1.trans a0
  have har : AnalyticAt ℝ R 0 :=
    (an (0,a 0) ⟨h0,hq.self_of_nhds⟩).comp (f := fun z : ℝ × ℝ => (z.2,a z.1))
      (analyticAt_snd.prod ((analyticAt_const (v := x)).add (analyticAt_fst.smul (analyticAt_const (v := n)))))
  have h1 : HasDerivAt (fun q => R (q,0)) n 0 := by
    have hd : HasDerivAt a n 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const n).const_add x)
    exact hd.congr_of_eventuallyEq (hq.mono fun q hh => (hζ _ hh).1)
  have h2 : HasDerivAt (fun r => R (0,r)) (Z x) 0 := by
    have hh := ((hζ _ hq.self_of_nhds).2 0 h0).2
    rw [show ζ (0,a 0) = x from he] at hh
    exact hh
  obtain ⟨E, hE, hE0, heq⟩ := box h (g.sub hx) hb har he h1 h2 (perp_ne hb hn hperp) hn
    (inner_cross_self_right _ _) (inner_cross_self_left _ _) (inner_eq_zero_symm.mp hperp)
  have iffG (q) (hq' : a q ∈ Metric.ball x δ) (r) (hr : r ∈ Ioo (-ε) ε) :
      R (q,r) ∈ G ↔ a q ∈ G := by
    let k := fun t => ζ (t,a q)
    have hh : AnalyticOnNhd ℝ k (Ioo (-ε) ε) :=
      fun t ht => (an (t,a q) ⟨ht,hq'⟩).comp (f := fun u => (u,a q))
        (analyticAt_id.prod analyticAt_const)
    have hstay := fun t (ht : t ∈ Ioo (-ε) ε) =>
      g.trapped_curve hm trap hw hh (hζ _ hq').2 ht
    have k0 : k 0 = a q := (hζ _ hq').1
    exact ⟨fun hg => k0 ▸ hstay _ hr hg 0 h0, fun hg => hstay _ h0 (k0.symm ▸ hg) _ hr⟩
  have hg : ∀ᶠ z in 𝓝 (0 : Space), E z ∈ G ↔ a z.1 ∈ G := by
    have hu : R 0 ∈ U := by rw [he]; exact g.sub hx
    filter_upwards [g.box_mem h hm ht har hu heq, (continuousAt_fst (p := (0 : Space))).eventually hq,
      (continuousAt_fst.comp (continuousAt_snd (p := (0 : Space)))).eventually
        (isOpen_Ioo.eventually_mem h0)] with z hmem hq' hr
    exact hmem.trans (iffG _ hq' _ hr)
  have hi : ∀ᶠ q in 𝓝[≠] 0, a q ∉ G := by
    refine (g.arc ha (a0.symm ▸ hx) (a0.symm ▸ hm x (g.sub hx))).resolve_left fun hall => ?_
    have hi := hg.and ((continuousAt_fst (p := (0 : Space))).eventually hall)
    have hin : G ∈ 𝓝 (E 0) := by
      have ht' : Tendsto E.symm (𝓝 (E 0)) (𝓝 0) := by
        simpa only [E.left_inv hE] using (E.symm.continuousAt (E.map_source hE)).tendsto
      filter_upwards [ht'.eventually hi, E.open_target.mem_nhds (E.map_source hE)] with y hy hy'
      simpa only [E.right_inv hy'] using hy.1.mpr hy.2
    exact notMem_empty _ (g.thin ▸ mem_interior_iff_mem_nhds.mpr hin)
  have hk : ∀ᶠ r in 𝓝 0, R (0,r) ∈ G :=
    (isOpen_Ioo.eventually_mem h0).mono fun r hr =>
      (iffG 0 hq.self_of_nhds r hr).mpr (a0.symm ▸ hx)
  refine ⟨E, fun r => R (0,r), hE, hE0, har.comp (f := fun r : ℝ => ((0 : ℝ),r))
    (analyticAt_const.prod analyticAt_id), he, ?_, ?_, Or.inr hk⟩
  · have hc : ContinuousAt (fun z : Space => z.2.1) 0 := continuousAt_fst.comp continuousAt_snd
    filter_upwards [hg, hc.eventually hk, (continuousAt_fst (p := (0 : Space))).eventually
      (eventually_nhdsWithin_iff.mp hi)] with z hgz hkz hiz
    exact hgz.trans ⟨fun h => ⟨by_contra fun hn => hiz hn h, hkz⟩,
      fun hh => by rw [hh.1, a0]; exact hx⟩
  · refine .of_forall fun t => ?_
    rw [heq, show R (0,0) = x from he, ← orbit h hl hxl]
    exact mem_range_self t

end QS.Inner
