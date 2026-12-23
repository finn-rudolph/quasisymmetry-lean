module

public import QS.Proofs.InnerRegular
public import QS.Lib.ConnectedFills
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

/-! # The two sides of a regular leaf (step C3.1 (a), (b))

Fix a point `w` of the solid. For a regular leaf `C` that does not contain
`w`, the outside of `C` is the component of `U \ C` that contains `w`. A
component that comes close to `C` on one side of a point contains that
whole side there, and then along all of the connected leaf. As `C`
disconnects the solid (step C2.1), there is a second component, which
occupies the other side. So the complement of the outside is, near every
point of `C`, exactly one side `{a (m - t) ≤ 0}`.
-/

@[expose] public section

namespace QS.Inner

open Set Filter Topology

variable {U C V D : Set E3} {m : E3 → ℝ} {w x : E3} {a t : ℝ}

/-- The component of `U \ C` that contains the point `w`. -/
noncomputable def outside (U C : Set E3) (w : E3) := connectedComponentIn (U \ C) w

/-- A point of `U` in the closure of the outside but not in it lies on `C`. -/
theorem boundary_in (ho : IsOpen U) (hc : IsClosed C) (hx : x ∈ closure (outside U C w))
    (hu : x ∈ U) (hn : x ∉ outside U C w) : x ∈ C := by
  by_contra he
  have ht : x ∈ U \ C := ⟨hu,he⟩
  obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    ((ho.sdiff hc).connectedComponentIn.eventually_mem (mem_connectedComponentIn ht))).exists
  apply hn
  unfold outside at *
  rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq hy']
  exact mem_connectedComponentIn ht

private theorem covers_side (hm : AnalyticOnNhd ℝ m U) (ho : IsOpen V) (hu : V ⊆ U)
    (hr : ∀ x ∈ V, gradient m x ≠ 0) (he : C = leaf V m t) (hx : x ∈ C)
    (h : x ∈ closure {z ∈ outside U C w | 0 < a * (m z - t)}) :
    ∀ᶠ z in 𝓝 x, 0 < a * (m z - t) → z ∈ outside U C w := by
  have hxV : x ∈ V := (show x ∈ leaf V m t from he ▸ hx).1
  have lin : IsLinearMap ℝ (fun z : Space => a * z.1) :=
    ⟨fun z y => mul_add _ _ _, fun r z => mul_left_comm _ _ _⟩
  obtain ⟨W, hw, sub, hW⟩ := section_near (hm _ (hu hxV)) (hr _ hxV) (ho.mem_nhds hxV)
    t (P := fun r => 0 < a * r) (convex_halfSpace_gt lin 0)
  obtain ⟨y, ⟨hy,hp⟩, hyW⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (eventually_mem_set.mpr hw)).exists
  have hsub : {z ∈ W | 0 < a * (m z - t)} ⊆ U \ C := by
    rintro z ⟨hz, hz'⟩
    refine ⟨hu (sub hz), fun hc => ?_⟩
    rw [he] at hc
    simp [hc.2] at hz'
  unfold outside at *
  rw [connectedComponentIn_eq hy]
  filter_upwards [hw] with z hz hp'
  exact hW.subset_connectedComponentIn ⟨hyW,hp⟩ hsub ⟨hz,hp'⟩

private theorem one_side (hm : AnalyticOnNhd ℝ m U) (op : IsOpen U) (con : IsPreconnected U)
    (ho : IsOpen V) (hu : V ⊆ U) (hr : ∀ x ∈ V, gradient m x ≠ 0)
    (he : C = leaf V m t) (hc : Regular U m C) (hw : w ∈ U \ C) :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ C, ∀ᶠ z in 𝓝 x,
      0 < a * (m z - t) → z ∈ outside U C w := by
  let O := outside U C w
  have hx : ¬ closure O ∩ U ⊆ O := by
    intro h
    obtain ⟨y, hy⟩ := hc.conn.1
    have H := con.subset_of_closure_inter_subset (op.sdiff hc.compact.isClosed).connectedComponentIn
      ⟨w, hw.1, mem_connectedComponentIn hw⟩ h
    exact (connectedComponentIn_subset _ _ (H (hc.sub hy))).2 hy
  obtain ⟨x, ⟨hx, hxU⟩, hn⟩ := not_subset.mp hx
  have hxC := boundary_in op hc.compact.isClosed hx hxU hn
  have hxV : x ∈ V := (show x ∈ leaf V m t from he ▸ hxC).1
  have fr : ∃ᶠ y in 𝓝 x, (y ∈ O ∧ 0 < 1 * (m y - t)) ∨ (y ∈ O ∧ 0 < -1 * (m y - t)) := by
    refine ((mem_closure_iff_frequently.mp hx).and_eventually (ho.eventually_mem hxV)).mono ?_
    rintro y ⟨hy, hyV⟩
    have hn' : m y ≠ t := fun ht => (connectedComponentIn_subset _ _ hy).2 (he.symm ▸ ⟨hyV,ht⟩)
    exact hn'.lt_or_gt.elim (fun h => Or.inr ⟨hy,by linarith⟩) (fun h => Or.inl ⟨hy,by linarith⟩)
  obtain ⟨a, ha, hit⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ x ∈ closure {z ∈ O | 0 < a * (m z - t)} :=
    (frequently_or_distrib.mp fr).elim (fun h => ⟨1, Or.inl rfl, mem_closure_iff_frequently.mpr h⟩)
      (fun h => ⟨-1, Or.inr rfl, mem_closure_iff_frequently.mpr h⟩)
  have ne : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have sub : C ⊆ closure {z ∈ O | 0 < a * (m z - t)} := by
    refine stay hc.conn.2 isClosed_closure ⟨x,hxC,hit⟩ ?_
    intro z hz h
    have hh := covers_side hm ho hu hr he hz h
    filter_upwards [hh.eventually_nhds] with y hy hyC
    rw [he] at hyC
    exact mem_closure_iff_frequently.mpr
      (((side_hits (hm _ (hu hyC.1)) (hr _ hyC.1) hyC.2 ne).and_eventually hy).mono
        fun _ hh => ⟨hh.2 hh.1, hh.1⟩)
  exact ⟨a,ha,fun z hz => covers_side hm ho hu hr he hz (sub hz)⟩

/-- Step C3.1 (b). Near every point of a regular leaf `C = {m = t}`, the
complement of the outside is one side `{a (m - t) ≤ 0}`, with the same
sign `a` along the leaf. -/
theorem signed_side (hm : AnalyticOnNhd ℝ m U) (op : IsOpen U) (con : IsPreconnected U)
    (hc : Regular U m C) (hw : w ∈ U \ C) :
    ∃ a t : ℝ, a ≠ 0 ∧ ∀ x ∈ C, m x = t ∧
      ∀ᶠ y in 𝓝 x, y ∈ U \ outside U C w ↔ a * (m y - t) ≤ 0 := by
  obtain ⟨V,t,ho,hu,hr,he⟩ := hc.level
  obtain ⟨a,ha,hA⟩ := one_side hm op con ho hu hr he hc hw
  have hn : ¬ U \ C ⊆ outside U C w := by
    intro h
    have eq := Subset.antisymm h (connectedComponentIn_subset _ _)
    apply Hypersurface.disconnects hc.compact hc.conn.1 (fun _ hx => hc.plane hm hx) op hc.sub
    rw [eq]
    exact isPreconnected_connectedComponentIn
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
  have dis (y) (hy : y ∈ outside U C w) (hy' : y ∈ outside U C v) : False := by
    unfold outside at *
    apply hv'
    rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq hy']
    exact mem_connectedComponentIn hv
  obtain ⟨b,hb,hB⟩ := one_side hm op con ho hu hr he hc hv
  have na : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have ne : a ≠ b := by
    rintro rfl
    obtain ⟨x,hx⟩ := hc.conn.1
    have hh : x ∈ leaf V m t := he ▸ hx
    obtain ⟨y, hp, hy, hy'⟩ := ((side_hits (hm _ (hu hh.1)) (hr _ hh.1) hh.2 na).and_eventually
      ((hA x hx).and (hB x hx))).exists
    exact dis y (hy hp) (hy' hp)
  have eq : b = -a := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all only [neg_neg, ne_eq, not_true_eq_false]
  subst b
  refine ⟨a,t,na,fun x hx => ?_⟩
  have hy : x ∈ leaf V m t := he ▸ hx
  refine ⟨hy.2, ?_⟩
  filter_upwards [hA x hx, hB x hx, ho.mem_nhds hy.1] with y h h' hyV
  refine ⟨fun hh => le_of_not_gt (fun hp => hh.2 (h hp)), fun hh => ⟨hu hyV,fun hyO => ?_⟩⟩
  rcases hh.eq_or_lt with hz | hz
  · have hh' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left na)
    exact (connectedComponentIn_subset _ _ hyO).2 (he.symm ▸ ⟨hyV,hh'⟩)
  · exact dis y hyO (h' (by rw [neg_mul]; exact neg_pos.mpr hz))

end QS.Inner
