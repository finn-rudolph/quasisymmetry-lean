module

public import QS.Proofs.InnerShell
import QS.Proofs.AnalyticConstantStrength
import QS.Lib.AnalyticCriticalValues
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Analytic.Uniqueness

/-! # The innermost set exists (step C3.2)

Choose filled leaves `D 0 ⊃ D 1 ⊃ ...`, each in the interior of the one
before, as follows. Enumerate a countable basis of the topology. At stage
`j`, if some filled leaf inside `D j` avoids the `j`-th basic set, take one
that does. Then the intersection `G` is contained in every filled leaf
that lies inside all `D j`: a point outside such a leaf has a basic
neighbourhood that the leaf avoids. Hence `G` contains no regular leaf,
since the filled leaf of a leaf just inside it would be a smaller
competitor.

`m` is constant on `G`. Its value on the boundary of `G` is the limit of
the values on the boundaries of the `D j`. If `m` took another value on
`G`, then, the critical values being countable (step C2.2), some regular
value in between would be attained inside `G`, and a component of its
level would be a regular leaf in `G`. As `m` is analytic and not constant,
`G` has empty interior.
-/

public section

namespace QS.Inner

open Set Filter Topology Analytic

variable {U Γ C K G : Set E3} {B : E3 → E3} {p s m T : E3 → ℝ} {w x : E3}
    {I : Set ℝ} {c : ℤ → E3 → ℂ} {D : ℕ → Set E3}

private theorem minimal (hm : AnalyticOnNhd ℝ m U) (op : IsOpen U) (con : IsPreconnected U)
    (h0 : Shell U m w K) :
    ∃ D : ℕ → Set E3, (∀ j, Shell U m w (D j)) ∧ (∀ j, D (j+1) ⊆ interior (D j)) ∧
      ∀ A, Shell U m w A → (∀ j, A ⊆ interior (D j)) → (⋂ j, D j) ⊆ A := by
  obtain ⟨B,hc,-,hb⟩ := TopologicalSpace.exists_countable_basis E3
  obtain ⟨V,hV⟩ := hc.exists_eq_range (by
    obtain ⟨v,hv,-⟩ := hb.mem_nhds_iff.mp (univ_mem (f := 𝓝 w))
    exact ⟨v,hv⟩)
  let S := {A : Set E3 // Shell U m w A}
  have step (i : ℕ) (A : S) : ∃ A' : S, A'.val ⊆ interior A.val ∧
      (∀ R : S, R.val ⊆ interior A.val → Disjoint (V i) R.val → Disjoint (V i) A'.val) := by
    by_cases h : ∃ R : S, R.val ⊆ interior A.val ∧ Disjoint (V i) R.val
    · obtain ⟨R,hR,hd⟩ := h
      exact ⟨R,hR,fun _ _ _ => hd⟩
    obtain ⟨L,hL,hsub⟩ := A.property.toFilled.next hm
    obtain ⟨h',hs,-⟩ := A.property.nest hm op con hL hsub
    exact ⟨⟨_,h'⟩,hs,fun R hR hd => (h ⟨R,hR,hd⟩).elim⟩
  choose F hf using step
  let R : ℕ → S := Nat.rec (motive := fun _ => S) ⟨K,h0⟩ F
  refine ⟨fun i => (R i).val, fun i => (R i).property, fun i => (hf i (R i)).1, ?_⟩
  intro A hA hsub z hz
  by_contra hn
  obtain ⟨v,hv,hzv,hs⟩ := hb.mem_nhds_iff.mp (hA.compact.isClosed.isOpen_compl.mem_nhds hn)
  rw [hV] at hv
  obtain ⟨i,rfl⟩ := hv
  have hd : Disjoint (V i) A := disjoint_left.mpr fun _ h h' => hs h h'
  exact disjoint_left.mp ((hf i (R i)).2 ⟨A,hA⟩ (hsub i) hd) hzv (mem_iInter.mp hz (i+1))

private theorem no_leaf (hm : AnalyticOnNhd ℝ m U) (op : IsOpen U) (con : IsPreconnected U)
    (hs : ∀ j, Shell U m w (D j)) (hn : ∀ j, D (j+1) ⊆ interior (D j))
    (hmin : ∀ A, Shell U m w A → (∀ j, A ⊆ interior (D j)) → (⋂ j, D j) ⊆ A)
    (hc : Regular U m C) (hsub : C ⊆ ⋂ j, D j) : False := by
  have h (j) := (hs j).nest hm op con hc ((hsub.trans (iInter_subset D (j+1))).trans (hn j))
  obtain ⟨ha,-,eq⟩ := h 0
  obtain ⟨C',hr,hi⟩ := ha.toFilled.next hm
  obtain ⟨ha',hs',-⟩ := ha.nest hm op con hr hi
  have sub := hmin _ ha' fun i => hs'.trans (interior_subset.trans (h i).2.1)
  obtain ⟨x,hx⟩ := hc.conn.1
  exact (eq.symm.subset hx).2 (hs' (sub (hsub hx)))

/-- `m` is constant on `G`: its value on the boundary is a limit of the
values on the leaves, and any other value attained in `G` would have to be
critical, since a regular one would give a leaf inside `G`. -/
private theorem core_level (hm : AnalyticOnNhd ℝ m U) (hg : IsCompact G) (hc : IsConnected G)
    (hu : G ⊆ U) (hfr : (frontier G).Nonempty)
    (hh : ∀ C, Regular U m C → C ⊆ G → False)
    (hs : ∀ j, Shell U m w (D j)) (ha : Antitone D) (he : G = ⋂ j, D j) :
    ∀ x ∈ G, ∀ y ∈ G, m x = m y := by
  obtain ⟨z,hz⟩ := hfr
  choose y hy using fun j => (hs j).regular.conn.1
  have ht (x) (hx : x ∈ frontier G) : Tendsto (fun j => m (y j)) atTop (𝓝 (m x)) :=
    Core.limit ha he (fun j _ h => (hs j).regular.const h (hy j)) hx hg.isClosed
      (hm x (hu (hg.isClosed.closure_eq.subset hx.1))).continuousAt
  have sm : m '' G ⊆ insert (m z) (m '' {x ∈ U | fderiv ℝ m x = 0}) := by
    rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    have ne : m x ≠ m z := fun e => hn (Or.inl e)
    have hl : leaf G m (m x) ⊆ interior G := by
      rintro y ⟨hy,he⟩
      by_contra h
      exact ne (he.symm.trans (tendsto_nhds_unique (ht y ⟨subset_closure hy,h⟩) (ht z hz)))
    have eq : leaf G m (m x) = leaf (interior G) m (m x) :=
      Subset.antisymm (fun _ h => ⟨hl h, h.2⟩) (fun _ h => ⟨interior_subset h.1,h.2⟩)
    have hk := compact_level hg (hm.continuousOn.mono hu) (m x)
    rw [eq] at hk
    have hr (y) (hy : y ∈ leaf (interior G) m (m x)) : gradient m y ≠ 0 := by
      intro h
      apply hn
      right
      exact ⟨y,⟨hu (interior_subset hy.1),by rw [← toDual_gradient,h,map_zero]⟩,hy.2⟩
    have H := component hm isOpen_interior (interior_subset.trans hu) hk hr ⟨hl ⟨hx,rfl⟩,rfl⟩
    exact hh _ H (fun _ h => interior_subset (connectedComponentIn_subset _ _ h).1)
  have ss := ((AnalyticCriticalValues.countable hm).insert (m z)).isTotallyDisconnected _ sm
    (hc.2.image m (hm.continuousOn.mono hu))
  exact fun _ hx _ hy => ss (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- Step C3.2. For an invariant `m` that is not constant there is an
innermost set: a decreasing sequence of filled leaves whose intersection
satisfies `Core`. -/
theorem innermost (d : ClosedData U Γ B p s I T c) (hm : Inv U Γ s I m)
    (hne : ∃ x ∈ U, ∃ y ∈ U, m x ≠ m y) : ∃ G D, Core U m G D := by
  have op := d.eq.equilibrium.isOpen
  have con := (connected_solid d.eq.solid).2
  obtain ⟨w,K,hK⟩ := first_shell d hm hne
  obtain ⟨D,hs,hn,hmin⟩ := minimal hm.1 op con hK
  let G := ⋂ j, D j
  have ha : Antitone D := antitone_nat_of_succ_le fun i => (hn i).trans interior_subset
  have hg : IsCompact G := (hs 0).compact.of_isClosed_subset
    (isClosed_iInter fun j => (hs j).compact.isClosed) (iInter_subset D 0)
  have hc : IsConnected G := isConnected_iInter_of_directed_compact ha.directed_ge
    (fun j => (hs j).compact) (fun j => (hs j).conn)
  have hu : G ⊆ U := (iInter_subset D 0).trans (hs 0).sub
  have hfr : (frontier G).Nonempty := nonempty_frontier_iff.mpr ⟨hc.1,fun he =>
    (hs 0).ext.2 (iInter_subset D 0 (show w ∈ G by rw [he]; trivial))⟩
  have hlevel := core_level hm.1 hg hc hu hfr
    (fun _ => no_leaf hm.1 op con hs hn hmin) hs ha rfl
  refine ⟨G,D,fun i => (hs i).toFilled,hn,rfl,hg,hc,?_,hlevel,?_⟩
  · unfold G
    rw [sdiff_iInter]
    exact isPreconnected_iUnion ⟨w,mem_iInter.mpr fun i => (hs i).ext⟩ fun i => (hs i).out
  · apply eq_empty_of_forall_notMem
    intro z hz
    have he : EqOn m (fun _ => m z) U :=
      hm.1.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const con (hu (interior_subset hz))
        ((isOpen_interior.eventually_mem hz).mono fun _ h =>
          hlevel _ (interior_subset h) _ (interior_subset hz))
    obtain ⟨x,hx,y,hy,hh⟩ := hne
    exact hh ((he hx).trans (he hy).symm)

end QS.Inner
