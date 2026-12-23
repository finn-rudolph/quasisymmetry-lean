module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # A compact hypersurface separates (step C2.1)

Let `G` be a closed subset of a simply connected, locally path-connected
space, which near each of its points is a coordinate plane in some chart.
Locally the complement has two sides. Two local choices of the positive
side agree up to a locally constant sign. These signs are the transition
functions of a two-sheeted covering, which has a section. So there is a
function on the complement of `G`, locally constant, that distinguishes
the two sides at every point of `G`. In a real normed space this is
applied in the whole space, also when separation is wanted inside an open
subset only: a nonempty compact hypersurface `G` in an open set `U` leaves
`U \ G` disconnected.
-/

open Filter Topology Set

namespace QS.Hypersurface

variable {X : Type*} [TopologicalSpace X] {G : Set X}

/-- Arbitrarily small neighbourhoods of `x` are cut by `G` into two nonempty
connected pieces, labelled by `f`. Values of `f` on `G` are irrelevant. -/
public def TwoSides (G : Set X) (x : X) (f : X → Bool) : Prop :=
  ∀ V ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ V ∧ ∀ b, IsConnected {y | y ∈ W ∧ y ∉ G ∧ f y = b}

private structure Chart (G : Set X) where
  dom : Set X
  op : IsOpen dom
  sign : X → Bool
  cont : ∀ x ∈ dom, x ∉ G → ContinuousAt sign x
  sides : ∀ x ∈ dom, x ∈ G → TwoSides G x sign

private theorem fixed {x : X} {f : X → Bool} (h : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, f y = f x :=
  h.eventually (show ∀ᶠ b in 𝓝 (f x), b = f x by simp [nhds_discrete])

private theorem TwoSides.hits {x : X} {f : X → Bool} (h : TwoSides G x f) (b : Bool) :
    ∃ᶠ y in 𝓝 x, y ∉ G ∧ f y = b := by
  intro hn
  obtain ⟨W, -, sub, hc⟩ := h _ hn
  obtain ⟨y, hy, hG, hf⟩ := (hc b).nonempty
  exact sub hy ⟨hG, hf⟩

private theorem Chart.compare (i j : Chart G) {x : X} (hi : x ∈ i.dom) (hj : x ∈ j.dom) :
    ∃ b, ∀ᶠ y in 𝓝 x, y ∉ G → (i.sign y ^^ j.sign y) = b := by
  by_cases hx : x ∈ G
  · obtain ⟨W, hw, sub, hc⟩ := i.sides x hi hx _ (j.op.mem_nhds hj)
    have hconst : ∀ a, ∃ c, ∀ y ∈ W, y ∉ G → i.sign y = a → j.sign y = c := by
      intro a
      obtain ⟨z, hz⟩ := (hc a).nonempty
      refine ⟨j.sign z, fun y hy hg ha => (hc a).isPreconnected.constant (f := j.sign)
        (fun w h => (j.cont w (sub h.1) h.2.1).continuousWithinAt) ⟨hy, hg, ha⟩ hz⟩
    obtain ⟨c, h⟩ := hconst false
    obtain ⟨d, k⟩ := hconst true
    have ne : c ≠ d := by
      obtain ⟨y, ⟨hg, hy⟩, hw'⟩ := ((j.sides x hj hx).hits (!c)).and_eventually
        (eventually_mem_set.mpr hw) |>.exists
      intro e
      have he : j.sign y = c := by
        cases ha : i.sign y
        · exact h y hw' hg ha
        · exact (k y hw' hg ha).trans e.symm
      rw [he] at hy
      cases c <;> contradiction
    refine ⟨c, ?_⟩
    filter_upwards [hw] with y hy hg
    cases ha : i.sign y
    · simp [h y hy hg ha]
    · rw [k y hy hg ha]
      cases c <;> cases d <;> first | contradiction | rfl
  · refine ⟨i.sign x ^^ j.sign x, ?_⟩
    filter_upwards [fixed (i.cont x hi hx), fixed (j.cont x hj hx)] with y h k _
    rw [h, k]

private noncomputable def flip (i j : Chart G) (x : X) : Bool := by
  classical
  exact if h : x ∈ i.dom ∩ j.dom then (i.compare j h.1 h.2).choose else false

private theorem flip_spec (i j : Chart G) {x : X} (h : x ∈ i.dom ∩ j.dom) :
    ∀ᶠ y in 𝓝 x, y ∉ G → (i.sign y ^^ j.sign y) = flip i j x := by
  rw [flip, dite_eq_left h]
  exact (i.compare j h.1 h.2).choose_spec

private theorem Chart.near (i : Chart G) {x : X} (hi : x ∈ i.dom) :
    ∃ᶠ y in 𝓝 x, y ∉ G := by
  by_cases hx : x ∈ G
  · exact ((i.sides x hi hx).hits true).mono fun _ h => h.1
  · exact fun h => h.self_of_nhds hx

private theorem flip_fixed (i j : Chart G) {x : X} (h : x ∈ i.dom ∩ j.dom) :
    ∀ᶠ y in 𝓝 x, flip i j y = flip i j x := by
  filter_upwards [(i.op.inter j.op).mem_nhds h,
    eventually_eventually_nhds.mpr (flip_spec i j h)] with y hy he
  obtain ⟨z, hz, h₁, h₂⟩ := ((i.near hy.1).and_eventually
    ((flip_spec i j hy).and he)).exists
  exact (h₁ hz).symm.trans (h₂ hz)

private noncomputable def cover (a : X → Chart G) (ha : ∀ x, x ∈ (a x).dom) :
    FiberBundleCore (Chart G) X Bool where
  baseSet i := i.dom
  isOpen_baseSet i := i.op
  indexAt := a
  mem_baseSet_at := ha
  coordChange i j x v := v ^^ flip i j x
  coordChange_self i x h v := by
    obtain ⟨y, hy, he⟩ := ((i.near h).and_eventually (flip_spec i i ⟨h, h⟩)).exists
    simp [← he hy]
  continuousOn_coordChange i j p h := by
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_prod_of_discrete_right.mpr
    apply (continuousAt_const (y := p.2 ^^ flip i j p.1)).congr
    filter_upwards [flip_fixed i j h.1] with _ he
    simp [he]
  coordChange_comp i j k x h v := by
    obtain ⟨y, hy, e, f, g⟩ := ((i.near h.1.1).and_eventually
      ((flip_spec i j h.1).and ((flip_spec j k ⟨h.1.2, h.2⟩).and
        (flip_spec i k ⟨h.1.1, h.2⟩)))).exists
    rw [← e hy, ← f hy, ← g hy]
    generalize i.sign y = r, j.sign y = s, k.sign y = t
    cases r <;> cases s <;> cases t <;> cases v <;> rfl

private theorem globalSign [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (closed : IsClosed G) (a : X → Chart G) (ha : ∀ x, x ∈ (a x).dom) :
    ∃ f : X → Bool, ContinuousOn f Gᶜ ∧ ∀ x ∈ G, TwoSides G x f := by
  let Z := cover a ha
  have hc : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := Bool) (E := Z.Fiber)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ := hc.existsUnique_continuousMap_lifts
    (.id X) x₀ ⟨x₀, false⟩ rfl
  have proj (y : X) : (σ y).proj = y := congrFun hσ y
  let f (y : X) := (σ y).snd ^^ (a y).sign y
  have local_eq (x : X) : ∃ c : Bool, ∀ᶠ y in 𝓝 x, y ∉ G → f y = (c ^^ (a x).sign y) := by
    let i := a x
    have hm : σ x ∈ (Z.localTriv i).source := by
      change (σ x).proj ∈ i.dom
      rw [proj]
      exact ha x
    have ht : ContinuousAt (fun y => (Z.localTriv i (σ y)).2) x :=
      ((Z.localTriv i).toOpenPartialHomeomorph.continuousAt hm |>.comp
        σ.continuous.continuousAt).snd
    refine ⟨(Z.localTriv i (σ x)).2, ?_⟩
    filter_upwards [i.op.mem_nhds (ha x), fixed ht] with y hy he hg
    rw [← he, FiberBundleCore.localTriv_apply]
    change f y = ((σ y).snd ^^ flip (a (σ y).proj) i (σ y).proj ^^ i.sign y)
    rw [proj, ← (flip_spec (a y) i ⟨ha y, hy⟩).self_of_nhds hg]
    unfold f
    cases (a y).sign y <;> cases i.sign y <;> cases (σ y).snd <;> rfl
  refine ⟨f, fun x hx => ?_, fun x hx V hv => ?_⟩
  · obtain ⟨c, he⟩ := local_eq x
    apply ContinuousAt.continuousWithinAt
    -- At a point off the hypersurface, use an ordinary (constant) chart.
    have h := fixed ((a x).cont x (ha x) hx)
    apply (continuousAt_const (y := c ^^ (a x).sign x)).congr
    filter_upwards [he, h, closed.isOpen_compl.mem_nhds hx] with y hy k hg
    rw [hy hg, k]
  · obtain ⟨c, he⟩ := local_eq x
    obtain ⟨W, hw, sub, hc⟩ := (a x).sides x (ha x) hx _ (inter_mem hv he)
    refine ⟨W, hw, fun y hy => (sub hy).1, fun b => ?_⟩
    convert hc (c ^^ b) using 1
    ext y
    simp only [mem_ofPred_eq]
    refine and_congr_right fun hy => and_congr_right fun hg => ?_
    rw [(sub hy).2 hg]
    cases c <;> cases b <;> cases (a x).sign y <;> decide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Metric

private theorem halfBall (p : ℝ × E) (hp : p.1 = 0) {r : ℝ} (hr : 0 < r) (b : Bool) :
    IsConnected {q ∈ ball p r | q.1 ≠ 0 ∧ decide (0 < q.1) = b} := by
  have lin : IsLinearMap ℝ (Prod.fst : ℝ × E → ℝ) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  cases b
  · have eq : {q ∈ ball p r | q.1 ≠ 0 ∧ decide (0 < q.1) = false} =
        ball p r ∩ {q | q.1 < 0} := by
      ext q
      simp only [mem_ofPred_eq, mem_inter_iff, decide_eq_false_iff_not, not_lt]
      exact and_congr_right fun _ => ⟨fun h => h.2.lt_of_ne h.1, fun h => ⟨h.ne, h.le⟩⟩
    rw [eq]
    refine ((convex_ball p r).inter (convex_halfSpace_lt lin 0)).isConnected
      ⟨(-r/2, p.2), ?_, show -r/2 < 0 by linarith⟩
    simp [mem_ball, Prod.dist_eq, hp, abs_of_pos hr, hr]
  · have eq : {q ∈ ball p r | q.1 ≠ 0 ∧ decide (0 < q.1) = true} =
        ball p r ∩ {q | 0 < q.1} := by
      ext q
      simp only [mem_ofPred_eq, mem_inter_iff, decide_eq_true_eq]
      exact and_congr_right fun _ => ⟨And.right, fun h => ⟨h.ne', h⟩⟩
    rw [eq]
    refine ((convex_ball p r).inter (convex_halfSpace_gt lin 0)).isConnected
      ⟨(r/2, p.2), ?_, show 0 < r/2 by linarith⟩
    simp [mem_ball, Prod.dist_eq, hp, abs_of_pos hr, hr]

private noncomputable def planeChart (e : OpenPartialHomeomorph X (ℝ × E))
    (h : ∀ x ∈ e.source, x ∈ G ↔ (e x).1 = 0) : Chart G where
  dom := e.source
  op := e.open_source
  sign x := decide (0 < (e x).1)
  cont x hx hg := by
    rcases lt_or_gt_of_ne (mt (h x hx).mpr hg) with hn | hp
    · apply (continuousAt_const (y := false)).congr
      filter_upwards [((e.continuousAt hx).fst).eventually (gt_mem_nhds hn)] with y hy
      exact (decide_eq_false (not_lt.mpr (le_of_lt hy))).symm
    · apply (continuousAt_const (y := true)).congr
      filter_upwards [((e.continuousAt hx).fst).eventually (lt_mem_nhds hp)] with y hy
      exact (decide_eq_true hy).symm
  sides x hx hg V hv := by
    have ht := e.map_source hx
    have hv' : e.symm ⁻¹' V ∈ 𝓝 (e x) :=
      e.symm.continuousAt ht (by rwa [e.left_inv hx])
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (e.open_target.mem_nhds ht) hv')
    refine ⟨e.source ∩ e ⁻¹' ball (e x) r, inter_mem (e.open_source.mem_nhds hx)
      (e.continuousAt hx (ball_mem_nhds _ hr)), ?_, fun b => ?_⟩
    · rintro y ⟨hy, hball⟩
      simpa only [mem_preimage, e.left_inv hy] using (sub hball).2
    have hc := (halfBall (e x) ((h x hx).mp hg) hr b).image e.symm
      (e.symm.continuousOn.mono fun q hq => (sub hq.1).1)
    convert hc using 1
    ext y
    constructor
    · rintro ⟨⟨hy, hb⟩, hn, hs⟩
      exact ⟨e y, ⟨hb, mt (h y hy).mpr hn, hs⟩, e.left_inv hy⟩
    · rintro ⟨q, ⟨hb, hn, hs⟩, rfl⟩
      have hq := (sub hb).1
      have hy := e.map_target hq
      refine ⟨⟨hy, ?_⟩, mt (h _ hy).mp ?_, ?_⟩
      · rwa [mem_preimage, e.right_inv hq]
      · rwa [e.right_inv hq]
      · simpa only [e.right_inv hq] using hs

/-- A closed, locally flat hypersurface in a simply connected space has a
sign function on its complement that distinguishes the two sides at each
of its points. The charts need not agree on which side is positive. -/
public theorem exists_sign [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (closed : IsClosed G) (flat : ∀ x ∈ G, ∃ e : OpenPartialHomeomorph X (ℝ × E),
      x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ G ↔ (e y).1 = 0) :
    ∃ f : X → Bool, ContinuousOn f Gᶜ ∧ ∀ x ∈ G, TwoSides G x f := by
  have atlas : ∀ x : X, ∃ i : Chart G, x ∈ i.dom := by
    intro x
    by_cases hx : x ∈ G
    · obtain ⟨e, he, h⟩ := flat x hx
      exact ⟨planeChart e h, he⟩
    · exact ⟨⟨Gᶜ, closed.isOpen_compl, fun _ => false, fun _ _ _ => continuousAt_const,
        fun _ h h' => (h h').elim⟩, hx⟩
  choose a ha using atlas
  exact globalSign closed a ha

/-- Step C2.1. A nonempty compact, locally flat hypersurface `S` in an open
subset `U` of a normed space disconnects it: `U \ S` is not connected. -/
public theorem disconnects {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {S U : Set A} (compact : IsCompact S) (hne : S.Nonempty)
    (flat : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph A (ℝ × E),
      x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ S ↔ (e y).1 = 0)
    (op : IsOpen U) (sub : S ⊆ U) : ¬ IsPreconnected (U \ S) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f, hf, hs⟩ := exists_sign compact.isClosed flat
  obtain ⟨W, -, hw, h⟩ := hs x hx U (op.mem_nhds (sub hx))
  obtain ⟨y, hy, ny, ey⟩ := (h true).nonempty
  obtain ⟨z, hz, nz, ez⟩ := (h false).nonempty
  intro hc
  have he := hc.constant (hf.mono fun _ h => h.2) ⟨hw hy, ny⟩ ⟨hw hz, nz⟩
  rw [ey, ez] at he
  contradiction

end QS.Hypersurface
