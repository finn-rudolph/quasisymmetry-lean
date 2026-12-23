module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Regular

/-! # Filling a connected set, and nested compact connected sets (step C2.5)

Two facts about connected sets. Let `C` be connected and relatively closed
in a connected open set `U`. Then `U` without one component of `U \ C` is
connected. And the intersection of a decreasing family of nonempty compact
connected sets is nonempty and connected.
-/

open Set Filter Topology

namespace QS

variable {X : Type*} [TopologicalSpace X]

/-- Fill all but one of the complementary components of a connected
relatively closed set in a connected open region. The result is connected. -/
public theorem isConnected_fill [LocallyConnectedSpace X] {U C : Set X}
    (hu : IsPreconnected U) (hop : IsOpen (U \ C)) (hc : IsConnected C) (sub : C ⊆ U)
    (x : X) : IsConnected (U \ connectedComponentIn (U \ C) x) := by
  let O := connectedComponentIn (U \ C) x
  let D := U \ O
  have cd : C ⊆ D := fun _ h => ⟨sub h, fun h' => (connectedComponentIn_subset _ _ h').2 h⟩
  refine ⟨hc.nonempty.mono cd, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  -- In a separation, the side missing C is open in the ambient space.
  have absorb (P Q : Set X) (p : IsOpen P) (q : IsOpen Q)
      (cov : D ⊆ P ∪ Q) (dis : D ∩ (P ∩ Q) = ∅) (cp : C ⊆ P) : D ⊆ P := by
    have nd : ∀ {y}, y ∈ D → y ∈ P → y ∈ Q → False :=
      fun hy hp hq => notMem_empty _ (dis ▸ (show _ ∈ D ∩ (P ∩ Q) from ⟨hy, hp, hq⟩))
    have op : IsOpen (D ∩ Q) := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨hy, hq⟩
      have hy' : y ∈ U \ C := ⟨hy.1, fun h => nd hy (cp h) hq⟩
      refine inter_mem (mem_of_superset (hop.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hy')) ?_) (q.mem_nhds hq)
      intro z hz
      refine ⟨(connectedComponentIn_subset _ _ hz).1, fun ho => hy.2 ?_⟩
      change y ∈ connectedComponentIn (U \ C) x
      rw [connectedComponentIn_eq ho, ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hy'
    have cover : U ⊆ (P ∪ O) ∪ (D ∩ Q) := by
      intro y hy
      by_cases h : y ∈ O
      · exact .inl (.inr h)
      exact (cov ⟨hy, h⟩).imp Or.inl (fun hq => ⟨⟨hy, h⟩, hq⟩)
    have disj : U ∩ ((P ∪ O) ∩ (D ∩ Q)) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro y ⟨-, hp | ho, hd, hq⟩
      · exact nd hd hp hq
      · exact hd.2 ho
    obtain ⟨z, hz⟩ := hc.nonempty
    have left := (isPreconnected_iff_subset_of_disjoint.mp hu _ _
      (p.union hop.connectedComponentIn) op cover disj).resolve_right
        (fun h => nd (cd hz) (cp hz) (h (sub hz)).2)
    exact fun y hy => (left hy.1).resolve_right hy.2
  intro P Q p q cov dis
  have dc : C ∩ (P ∩ Q) = ∅ := subset_empty_iff.mp
    ((inter_subset_inter cd Subset.rfl).trans dis.subset)
  rcases isPreconnected_iff_subset_of_disjoint.mp hc.2 _ _ p q (cd.trans cov) dc with h | h
  · exact .inl (absorb P Q p q cov dis h)
  · rw [union_comm] at cov
    rw [inter_comm P] at dis
    exact .inr (absorb Q P q p cov dis h)

/-- A filtered intersection of nonempty compact connected subsets of a
Hausdorff space is nonempty and connected. -/
public theorem isConnected_iInter_of_directed_compact [T2Space X] {ι : Type*} [Nonempty ι]
    {D : ι → Set X} (hd : Directed (· ⊇ ·) D) (hk : ∀ i, IsCompact (D i))
    (hc : ∀ i, IsConnected (D i)) : IsConnected (⋂ i, D i) := by
  refine ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    hd (fun i => (hc i).1) hk (fun i => (hk i).isClosed), ?_⟩
  have hK : IsCompact (⋂ i, D i) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hk i).of_isClosed_subset (isClosed_iInter fun j => (hk j).isClosed) (iInter_subset D i)
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hK.isClosed]
  intro P Q p q cov dis
  obtain ⟨A, B, a, b, pa, qb, ab⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK.inter_right p) (hK.inter_right q)
      (dis.mono inter_subset_right inter_subset_right)
  have sub : (⋂ i, D i) ⊆ A ∪ B := fun _ hx =>
    (cov hx).imp (fun h => pa ⟨hx, h⟩) (fun h => qb ⟨hx, h⟩)
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact' hd hk (fun j => (hk j).isClosed)
    ((a.union b).mem_nhdsSet.mpr sub)
  rcases isPreconnected_iff_subset_of_disjoint.mp (hc i).2 A B a b hi
      (by rw [ab.inter_eq, inter_empty]) with ha | hb
  · exact .inl fun _ hx => (cov hx).resolve_right fun h =>
      disjoint_left.mp ab (ha (iInter_subset D i hx)) (qb ⟨hx, h⟩)
  · exact .inr fun _ hx => (cov hx).resolve_left fun h =>
      disjoint_left.mp ab (pa ⟨hx, h⟩) (hb (iInter_subset D i hx))

end QS
