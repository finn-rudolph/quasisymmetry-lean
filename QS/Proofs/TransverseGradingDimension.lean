module

public import QS.Proofs.TransverseGradingChart
public import QS.Proofs.TransverseAlgAxis
public import QS.Proofs.AlgFastBranchDimension

/-! The additional root is algebraic on the orbit surface. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast.Branch QS.MomentField QS.RankMixed.MixedArc

noncomputable section

variable [CharZero LField] {z : Jet LField} {J : LField}

omit [CharZero LField] in
private theorem base_le (hj : J^2 = -1) (k G : LField) :
    pairBase J k G ≤ QS.PressurePlace.realField (IntermediateField.adjoin ℂ {G,k}) := by
  let R := IntermediateField.adjoin ℂ ({G,k} : Set LField)
  have he : J ∈ R := by
    have hc : QS.PressurePlace.ii ∈ R := R.algebraMap_mem _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans QS.PressurePlace.complexConst.I_sq.symm)
      with e | e
    · rw [e]; exact hc
    rw [e]; exact neg_mem hc
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.insert_subset_iff]
  refine ⟨IntermediateField.subset_adjoin ℂ _ (by simp),?_⟩
  change unitBase _ _ ≤ _
  apply IntermediateField.adjoin_le_iff.mpr
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨IntermediateField.subset_adjoin ℂ _ (by simp),he⟩

theorem Site.two {B : Subalgebra ℂ LField} (w : Site z B) (h : Path z) (hj : J^2 = -1)
    (hs : z.orbit ≤ closure (pairBase J z.K z.G)) : Two B := by
  apply two_of_surface (k := z.K) (G := z.G)
  let S := surfaceField z.K z.G
  have sub (v) (hv : v ∈ z.orbit) : v ∈ S :=
    mem_algebraicClosure_iff.mpr (Puiseux.isAlgebraic_of_le (base_le hj z.K z.G)
      (in_closure.mp (hs hv)))
  have st : z.states ⊆ z.orbit := IntermediateField.subset_adjoin ℝ _
  have K : z.K ∈ z.orbit := st (by simp [Jet.states])
  have X : z.X ∈ z.orbit := st (by simp [Jet.states])
  have P : z.p ∈ z.orbit := st (by simp [Jet.states])
  have T : z.T ∈ z.orbit := st (by simp [Jet.states])
  have G : z.G ∈ z.orbit := add_mem (pow_mem P 2) (pow_mem T 2)
  have β : Projective.angular z ∈ z.orbit :=
    div_mem (sub_mem (mul_mem P (h.closed.mem _ T)) (mul_mem T (h.closed.mem _ P))) G
  have hx : x z ∈ z.orbit := div_mem X P
  have ht : -t z ∈ z.orbit := neg_mem (div_mem T P)
  have hy : y z ∈ z.orbit := add_mem (div_mem K G) (ofNat_mem _ 4)
  have hd : denom (x z) (-t z) (y z) ∈ z.orbit :=
    mul_mem (mul_mem (sub_mem hy (ofNat_mem _ 4)) (add_mem (one_mem _) (pow_mem ht 2)))
      (pow_mem (sub_mem (one_mem _) hx) 2)
  have hu : w.u.val ∈ S := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    apply mem_algebraicClosure_iff.mp
    rw [eq_inv_of_mul_eq_one_right w.root]
    exact inv_mem (sub _ hd)
  have he : basisSet z w.u.val ⊆ S := by
    intro v hv
    simp only [basisSet,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact sub _ hx
    · exact sub _ ht
    · exact sub _ (div_mem (sub_mem (div_mem (h.closed.mem _ G)
        (mul_mem (ofNat_mem _ 2) G)) P) P)
    · exact sub _ (div_mem β P)
    · exact sub _ (div_mem (h.closed.mem _ β) (pow_mem P 2))
    · exact sub _ hy
    · exact sub _ (inv_mem P)
    exact hu
  intro v hv
  rw [w.gen] at hv
  induction hv using Algebra.adjoin_induction with
  | mem v h => exact he h
  | algebraMap c => exact S.algebraMap_mem ⟨_,IntermediateField.algebraMap_mem _ c⟩
  | add _ _ _ _ h g => exact add_mem h g
  | mul _ _ _ _ h g => exact mul_mem h g

end
end QS.RankTransverse.V.Fast.Grading
