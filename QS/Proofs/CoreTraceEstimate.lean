module

public import QS.Proofs.CoreTraceRows

/-! Obtain the trace estimate by compactness of the normalized traced jets and the
second kernel computation. -/

public section
namespace QS.CoreTrace
open CoreVariation Set Filter Topology

variable {B K : E3 → E3} {p : E3 → ℝ} {e x : E3} {O : Set E3}

/-- The traced system gives the bound on `∇³Δ(U,V)` once we have the corresponding estimate for `d`. -/
theorem trace_from_strain (hS : Setting O B K p) (o : E3) (hx : x ∈ O)
    (hg : Guards B p e x) {C : ℝ}
    (hd : ∀ y ∈ O, ∑ l : Fin 3 → Fin 3, |pds (List.ofFn l) (lap (vard B K p o e)) y| ≤
      C * jetNorm 4 (varU B K o e) (varV B o e) y) :
    ∃ O' : Set E3, IsOpen O' ∧ x ∈ O' ∧ O' ⊆ O ∧ ∃ C' : ℝ, ∀ y ∈ O',
      ∑ l : Fin 3 → Fin 3, ∑ m : Fin 3 ⊕ Fin 3,
          |pds (List.ofFn l) (lap (pairComp (varU B K o e) (varV B o e) m)) y| ≤
        C' * jetNorm 4 (varU B K o e) (varV B o e) y := by
  let F := fun r : (Fin 3 → Fin 3) × (Fin 3 ⊕ Fin 3) =>
    pds (List.ofFn r.1) (lap (pairComp (varU B K o e) (varV B o e) r.2))
  suffices ∃ O' : Set E3, IsOpen O' ∧ x ∈ O' ∧ O' ⊆ O ∧ ∃ C' : ℝ, ∀ y ∈ O',
      ∑ i, |F i y| ≤ C' * jetNorm 4 (varU B K o e) (varV B o e) y by
    simpa only [F, Fintype.sum_prod_type] using this
  apply bound_of_limits hS.isOpen hx (hS.varU_smooth o e) (hS.varV_smooth o e)
  intro b v hv
  let W : VectorCubic := fun k m i j => v (![k,i,j], .inl m)
  let Z : VectorCubic := fun k m i j => v (![k,i,j], .inr m)
  have hw : Traces b (varU B K o e) W := by
    intro m k i j
    have h := hv (![k,i,j], .inl m)
    simp only [F, triple_list] at h
    exact ⟨IsLinOrder.compX m, le_rfl, h⟩
  have hz : Traces b (varV B o e) Z := by
    intro m k i j
    have h := hv (![k,i,j], .inr m)
    simp only [F, triple_list] at h
    exact ⟨IsLinOrder.compY m, le_rfl, h⟩
  have ht : ∀ k i j, Top b 0 true [k,i,j] (vard B K p o e) 0 := by
    intro k i j
    refine ⟨hS.vard_order o e, le_rfl, b.small_of_bound (C := C) (b.op.mem_nhds hx) ?_⟩
    intro y hy
    have h := (Finset.single_le_sum
      (f := fun l : Fin 3 → Fin 3 => |pds (List.ofFn l) (lap (vard B K p o e)) y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ ![k,i,j])).trans (hd y hy)
    rw [triple_list] at h
    exact h
  obtain ⟨hW,hZ⟩ := (frozen_rows hS hw hz ht).kernel hg.axes hg.p_eq hg.shear hg.drift
  funext r
  rcases r with ⟨l, m | m⟩
  · have h : v (![l 0,l 1,l 2], .inl m) = 0 := by
      change W (l 0) m (l 1) (l 2) = 0
      rw [hW]; rfl
    rwa [triple_fun] at h
  · have h : v (![l 0,l 1,l 2], .inr m) = 0 := by
      change Z (l 0) m (l 1) (l 2) = 0
      rw [hZ]; rfl
    rwa [triple_fun] at h

end QS.CoreTrace
