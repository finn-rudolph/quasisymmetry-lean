module

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
public import QS.Defs.NestedEquilibrium
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The innermost set (steps C3.2 to C3.4)

Let `m` be an invariant that is not constant. A regular leaf of `m` is a
compact connected set that is a whole level of `m` in some open set on
which `∇m ≠ 0`. A filled leaf is a compact set `D` whose boundary is a
regular leaf and which lies on one side of it. The structure `Core`
describes the intersection `G` of a strictly decreasing sequence of filled
leaves `D j` that contains no regular leaf: `G` is compact and connected,
`m` is constant on it, it has empty interior, and its complement in `U` is
connected. This file draws the consequences that need only topology.

* A connected set that meets `G` and leaves it crosses the boundary of
  `D j` for all large `j` (`Core.hits`).
* A function that is constant on each of these boundaries is constant on
  `G` (`Core.constant`, step C3.2), and if it is also differentiable at a
  point of `G`, its differential vanishes there (`Core.differential`,
  step C3.3): on two opposite rays it would take values above and below.
* A connected set on which `m` is constant and which meets `G` lies in `G`
  (`Core.capture`). An analytic arc through a point of `G` lies in `G` near
  the point, or meets `G` only there (`Core.arc`, step C3.4).
-/

public section

namespace QS.Inner

open Set Filter Topology

/-- A regular leaf of `m` (step C1.7): a compact connected set that is a
whole level of `m` in an open set on which `∇m ≠ 0`. The open set need not
consist of field lines. -/
structure Regular (U : Set E3) (m : E3 → ℝ) (C : Set E3) : Prop where
  compact : IsCompact C
  conn : IsConnected C
  level : ∃ V t, IsOpen V ∧ V ⊆ U ∧ (∀ x ∈ V, gradient m x ≠ 0) ∧ C = leaf V m t

variable {U C S G : Set E3} {m f : E3 → ℝ}

/-- A regular leaf lies in `U`. -/
theorem Regular.sub (h : Regular U m C) : C ⊆ U := by
  obtain ⟨V, t, -, hV, -, rfl⟩ := h.level
  exact fun _ hx => hV hx.1

/-- `m` is constant on a regular leaf. -/
theorem Regular.const (h : Regular U m C) {x y : E3} (hx : x ∈ C) (hy : y ∈ C) :
    m x = m y := by
  obtain ⟨V, t, -, -, -, rfl⟩ := h.level
  exact hx.2.trans hy.2.symm

/-- A connected set that meets a closed set `C`, and stays in `C` near each
of its points in `C`, lies in `C`. -/
theorem stay (hs : IsPreconnected S) (hc : IsClosed C) (hit : (S ∩ C).Nonempty)
    (loc : ∀ x ∈ S, x ∈ C → ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ C) : S ⊆ C := by
  obtain ⟨x, hx, hxC⟩ := hit
  have he (z) (hz : z ∈ S) : ∀ᶠ y in 𝓝[S] z, z ∈ C ↔ y ∈ C := by
    rw [eventually_nhdsWithin_iff]
    by_cases h : z ∈ C
    · exact (loc z hz h).mono fun _ hy hyS => iff_of_true h (hy hyS)
    · filter_upwards [hc.isOpen_compl.mem_nhds h] with y hy _
      exact iff_of_false h hy
  intro y hy
  exact (hs.induction₂ (fun z w => z ∈ C ↔ w ∈ C) he
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp hxC

/-- A connected set on which `m` is constant and which meets a regular leaf lies in the leaf. -/
theorem Regular.capture (h : Regular U m C) (hs : IsPreconnected S)
    (hit : (S ∩ C).Nonempty) (hm : ∀ x ∈ S, ∀ y ∈ S, m x = m y) : S ⊆ C := by
  apply stay hs h.compact.isClosed hit
  obtain ⟨V, t, ho, -, -, rfl⟩ := h.level
  intro x hx hxC
  filter_upwards [ho.mem_nhds hxC.1] with y hy hyS
  exact ⟨hy, (hm y hyS x hx).trans hxC.2⟩

/-- A filled leaf (step C3.1): a compact set whose boundary is a regular
leaf `{m = t}`, and which near its boundary is one side `{a (m - t) ≤ 0}`. -/
structure Filled (U : Set E3) (m : E3 → ℝ) (D : Set E3) : Prop where
  compact : IsCompact D
  sub : D ⊆ U
  regular : Regular U m (frontier D)
  side : ∃ a t : ℝ, a ≠ 0 ∧ ∀ x ∈ frontier D, m x = t ∧
    ∀ᶠ y in 𝓝 x, y ∈ D ↔ a * (m y - t) ≤ 0

/-- The innermost set `G` (step C3.2): the intersection of filled leaves
`D j`, each in the interior of the one before. It is compact and
connected, its complement in `U` is connected, `m` is constant on it, and
it has empty interior. -/
structure Core (U : Set E3) (m : E3 → ℝ) (G : Set E3) (D : ℕ → Set E3) : Prop where
  filled : ∀ j, Filled U m (D j)
  nesting : ∀ j, D (j+1) ⊆ interior (D j)
  inter : G = ⋂ j, D j
  compact : IsCompact G
  conn : IsConnected G
  outside : IsPreconnected (U \ G)
  const : ∀ x ∈ G, ∀ y ∈ G, m x = m y
  thin : interior G = ∅

namespace Core

variable {D : ℕ → Set E3} (h : Core U m G D)
include h

/-- `G` lies in every `D j`. -/
theorem subD (j : ℕ) : G ⊆ D j := h.inter ▸ iInter_subset D j

/-- `G` lies in `U`. -/
theorem sub : G ⊆ U := (h.subD 0).trans (h.filled 0).sub

/-- The sets `D j` decrease. -/
theorem anti : Antitone D :=
  antitone_nat_of_succ_le fun j => (h.nesting j).trans interior_subset

/-- `G` does not meet the boundary of any `D j`. -/
theorem avoid {x : E3} (hx : x ∈ G) (j : ℕ) : x ∉ frontier (D j) :=
  fun hz => hz.2 (h.nesting j (h.subD _ hx))

/-- Every open set that contains `G` contains `D j` for all large `j`. -/
theorem shrink {W : Set E3} (ho : IsOpen W) (hw : G ⊆ W) :
    ∀ᶠ j in atTop, D j ⊆ W := by
  rw [h.inter] at hw
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact' h.anti.directed_ge
    (fun j => (h.filled j).compact) (fun j => (h.filled j).compact.isClosed)
    (ho.mem_nhdsSet.mpr hw)
  exact (eventually_ge_atTop i).mono fun _ he => (h.anti he).trans hi

omit h in
/-- A connected set that meets the intersection of a decreasing sequence
and is not contained in it meets the boundary of every member from some
index on. -/
theorem crossing (hs : IsPreconnected S) (ha : Antitone D)
    (hit : (S ∩ ⋂ j, D j).Nonempty) (out : ¬ S ⊆ ⋂ j, D j) :
    ∀ᶠ j in atTop, (S ∩ frontier (D j)).Nonempty := by
  obtain ⟨x, hx, hxD⟩ := hit
  obtain ⟨y, hy, hyD⟩ := not_subset.mp out
  obtain ⟨i, hi⟩ := not_forall.mp (mt mem_iInter.mpr hyD)
  filter_upwards [eventually_ge_atTop i] with j hj
  by_contra hn
  have dis (z) (hz : z ∈ S) (hc : z ∈ closure (D j)) : z ∈ interior (D j) := by
    by_contra hh
    exact hn ⟨z, hz, hc, hh⟩
  have H := hs.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure))
    (fun z hz => or_iff_not_imp_right.mpr fun h => dis z hz (not_not.mp h))
    ⟨x, hx, dis x hx (subset_closure (mem_iInter.mp hxD j))⟩
  exact hi (ha hj (interior_subset (H hy)))

/-- A connected set that meets `G` and leaves it meets the boundary of `D j`
for all large `j`. -/
theorem hits (hs : IsPreconnected S) (hit : (S ∩ G).Nonempty) (out : ¬ S ⊆ G) :
    ∀ᶠ j in atTop, (S ∩ frontier (D j)).Nonempty :=
  crossing hs h.anti (by rwa [← h.inter]) (by rwa [← h.inter])

/-- Step C3.4, the topological part. A connected set on which `m` is
constant and which meets `G` lies in `G`. -/
theorem capture (hs : IsPreconnected S) (hit : (S ∩ G).Nonempty)
    (hm : ∀ x ∈ S, ∀ y ∈ S, m x = m y) : S ⊆ G := by
  by_contra hn
  obtain ⟨j, hj⟩ := (h.hits hs hit hn).exists
  obtain ⟨x, hx, hxG⟩ := hit
  exact h.avoid hxG j ((h.filled j).regular.capture hs hj hm hx)

/-- Step C3.4. An analytic arc through a point of `G` stays in `G` near the
point, or meets `G` near it only at the point. -/
theorem arc {k : ℝ → E3} (hk : AnalyticAt ℝ k 0) (hg : k 0 ∈ G)
    (hm : AnalyticAt ℝ m (k 0)) :
    (∀ᶠ r in 𝓝 0, k r ∈ G) ∨ ∀ᶠ r in 𝓝[≠] 0, k r ∉ G := by
  rcases (hm.comp hk).eventually_eq_or_eventually_ne (analyticAt_const (v := m (k 0))) with e | e
  · left
    obtain ⟨s, hs, ho, h0⟩ := mem_nhds_iff.mp (e.and hk.eventually_analyticAt)
    obtain ⟨a, b, hab, hs'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds h0)
    have sub : k '' Ioo a b ⊆ G := by
      refine h.capture (isPreconnected_Ioo.image _ ?_) ⟨k 0, ⟨0, hab, rfl⟩, hg⟩ ?_
      · exact fun z hz => (hs (hs' hz)).2.continuousAt.continuousWithinAt
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact (hs (hs' hx)).1.trans (hs (hs' hy)).1.symm
    filter_upwards [Ioo_mem_nhds hab.1 hab.2] with z hz
    exact sub ⟨z, hz, rfl⟩
  · exact .inr (e.mono fun r hr hx => hr (h.const _ hx _ hg))

omit h in
/-- At a boundary point of `G` the values of `f` on the boundaries of the
`D j` converge to the value of `f`. -/
theorem limit {v : ℕ → ℝ} (ha : Antitone D)
    (hi : G = ⋂ j, D j) (hv : ∀ j, ∀ x ∈ frontier (D j), f x = v j)
    {x : E3} (hx : x ∈ frontier G) (hg : IsClosed G) (hf : ContinuousAt f x) :
    Tendsto v atTop (𝓝 (f x)) := by
  rw [hg.frontier_eq] at hx
  refine tendsto_def.mpr fun W hw => ?_
  obtain ⟨r, hr, hW⟩ := Metric.mem_nhds_iff.mp (hf.preimage_mem_nhds hw)
  have hc := (convex_ball x r).isPreconnected
  have hh : ¬ Metric.ball x r ⊆ G :=
    fun H => hx.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset (Metric.ball_mem_nhds x hr) H))
  rw [hi] at hx hh
  filter_upwards [crossing hc ha ⟨x, Metric.mem_ball_self hr, hx.1⟩ hh] with j hj
  obtain ⟨z, hz, hz'⟩ := hj
  exact show v j ∈ W from hv j z hz' ▸ (show f z ∈ W from hW hz)

/-- Step C3.2. A continuous function that is constant on the boundary of
each `D j` is constant on `G`. -/
theorem constant (hf : ContinuousOn f U)
    (hv : ∀ j, ∀ x ∈ frontier (D j), ∀ y ∈ frontier (D j), f x = f y)
    (ho : IsOpen U) {x y : E3} (hx : x ∈ G) (hy : y ∈ G) : f x = f y := by
  choose z hz using fun j => (h.filled j).regular.conn.nonempty
  have hg : frontier G = G := by rw [h.compact.isClosed.frontier_eq, h.thin, sdiff_empty]
  have l (a) (ha : a ∈ G) : Tendsto (fun j => f (z j)) atTop (𝓝 (f a)) :=
    limit h.anti h.inter (fun j b hb => hv j b hb _ (hz j)) (hg.symm ▸ ha) h.compact.isClosed
      (hf.continuousAt (ho.mem_nhds (h.sub ha)))
  exact tendsto_nhds_unique (l x hx) (l y hy)

/-- An arc that leaves `G` to one side meets the boundary of `D j` there, for
all large `j`. -/
theorem visit {k : ℝ → E3} (hg : k 0 ∈ G) (hc : ∀ᶠ r in 𝓝 0, ContinuousAt k r)
    {P : ℝ → Prop} (hp : ∀ᶠ r in 𝓝[>] 0, P r ∧ k r ∉ G) :
    ∀ᶠ j in atTop, ∃ r, P r ∧ k r ∈ frontier (D j) := by
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.and (eventually_nhdsWithin_iff.mp hp))
  obtain ⟨q, hq, hq'⟩ := exists_between hab.2
  have he (r) (hr : r ∈ Icc 0 q) := hs (show r ∈ Ioo a b from
    ⟨hab.1.trans_le hr.1, hr.2.trans_lt hq'⟩)
  have hit := h.hits (isPreconnected_Icc.image k
    (fun r hr => (he r hr).1.continuousWithinAt)) ⟨k 0, ⟨0, left_mem_Icc.mpr hq.le, rfl⟩, hg⟩
    (fun h => ((he q (right_mem_Icc.mpr hq.le)).2 hq).2
      (h ⟨q, right_mem_Icc.mpr hq.le, rfl⟩))
  filter_upwards [hit] with j hj
  obtain ⟨_, ⟨r, hr, rfl⟩, hh⟩ := hj
  have hn : 0 < r := hr.1.lt_of_ne (by rintro rfl; exact h.avoid hg j hh)
  exact ⟨r, ((he r hr).2 hn).1, hh⟩

private theorem positive_visit {x v : E3} (hx : x ∈ G) (hf : DifferentiableAt ℝ f x)
    (he : ∀ z ∈ G, f z = f x) (hv : 0 < fderiv ℝ f x v) :
    ∀ᶠ j in atTop, ∃ y ∈ frontier (D j), f x < f y := by
  let k := fun t : ℝ => x + t • v
  have hk : k 0 = x := by simp [k]
  have hd : HasDerivAt k v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have df := (show DifferentiableAt ℝ f (k 0) by rwa [hk]).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hk] at df
  have pos : ∀ᶠ r in 𝓝[>] 0, f x < f (k r) ∧ k r ∉ G := by
    filter_upwards [df.tendsto_slope_zero_right.eventually (lt_mem_nhds hv),
      self_mem_nhdsWithin] with r hr hpos
    simp only [mem_Ioi, Function.comp_apply, zero_add, hk, smul_eq_mul] at hr hpos
    have H := sub_pos.mp (pos_of_mul_pos_right hr (inv_pos.mpr hpos).le)
    exact ⟨H, fun hn => H.ne (he _ hn).symm⟩
  have hc : Continuous k := by unfold k; fun_prop
  filter_upwards [h.visit (hk.symm ▸ hx) (.of_forall fun _ => hc.continuousAt) pos] with j hj
  obtain ⟨r, hr, h'⟩ := hj
  exact ⟨k r, h', hr⟩

/-- Step C3.3. A function that is constant on `G` and on the boundary of
each `D j` has zero differential at every point of `G` where it is
differentiable. Otherwise it would be larger on one ray and smaller on the
opposite ray, and both rays meet the boundary of the same `D j`. -/
theorem differential {x : E3} (hx : x ∈ G) (hf : DifferentiableAt ℝ f x)
    (he : ∀ z ∈ G, f z = f x)
    (hv : ∀ j, ∀ y ∈ frontier (D j), ∀ z ∈ frontier (D j), f y = f z) :
    fderiv ℝ f x = 0 := by
  have np (v : E3) : ¬ 0 < fderiv ℝ f x v := by
    intro hp
    have hn : 0 < fderiv ℝ (-f) x (-v) := by
      rw [fderiv_neg, neg_apply, map_neg, neg_neg]
      exact hp
    obtain ⟨j, ⟨y, hy, hxy⟩, z, hz, hxz⟩ := ((h.positive_visit hx hf he hp).and
      (h.positive_visit hx hf.neg (fun z hz => congrArg Neg.neg (he z hz)) hn)).exists
    exact hxy.not_ge (by rw [hv j y hy z hz]; exact (neg_lt_neg_iff.mp hxz).le)
  refine ContinuousLinearMap.ext fun v => le_antisymm (not_lt.mp (np v)) ?_
  simpa using not_lt.mp (np (-v))

end Core
end QS.Inner
