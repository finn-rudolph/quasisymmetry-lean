module

public import QS.Lib.ActiveClockFieldDeriv
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Truncating a differential field to finite jets

The generator count need only bound a set over which the jets are algebraic.
It need not give an independent transcendence basis.
-/

public section

namespace QS.ActiveClock

open IntermediateField

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  {u : K} {f : ℕ → K} {n : ℕ}

private theorem mem_closure_iff {S : Set K} {x : K} :
    x ∈ (AlgebraicIndependent.matroid F K).closure S ↔ IsAlgebraic (adjoin F S) x := by
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
    Subalgebra.mem_algebraicClosure, IntermediateField.isAlgebraic_adjoin_iff]

/-- In a set algebraic over at most n generators, some one of the first
n+1 terms is algebraic over its predecessors. The index may be zero. -/
theorem dependent_index {S : Set K} (hcard : S.encard ≤ n)
    (hf : ∀ i ≤ n, IsAlgebraic (adjoin F S) (f i)) :
    ∃ i ≤ n, IsAlgebraic (adjoin F (f '' Set.Iio i)) (f i) := by
  by_contra! h
  let M := AlgebraicIndependent.matroid F K
  have hstep : ∀ i ≤ n + 1, M.eRk (f '' Set.Iio i) = i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have he : f i ∈ M.E \ M.closure (f '' Set.Iio i) :=
        ⟨Set.mem_univ _, fun he => h i (by omega) (mem_closure_iff.mp he)⟩
      have heq : Set.Iio (i + 1) = insert i (Set.Iio i) := by
        ext j
        simp only [Set.mem_Iio, Set.mem_insert_iff]
        omega
      rw [heq, Set.image_insert_eq, Matroid.eRk_insert_eq_add_one he, ih (by omega),
        Nat.cast_succ]
  have hs : f '' Set.Iio (n + 1) ⊆ M.closure S := by
    rintro _ ⟨i, hi, rfl⟩
    exact mem_closure_iff.mpr (hf i (Nat.lt_succ_iff.mp hi))
  have hle := M.eRk_mono hs
  rw [hstep _ le_rfl, M.eRk_closure_eq] at hle
  have hn := hle.trans ((M.eRk_le_encard S).trans hcard)
  exact Nat.not_succ_le_self n (by exact_mod_cast hn)

/-- Once the i-th derivative is algebraic over the earlier ones,
the field through i is closed under D. No minimality of i is needed. -/
theorem closed_through [CharZero F] {D : K → K} (hD : IsDerivative D)
    (hc : ∀ c : F, D (algebraMap F K c) = 0) (hf : ∀ i, f (i + 1) = D (f i))
    (hdep : IsAlgebraic (adjoin F (f '' Set.Iio n)) (f n)) :
    ∀ x ∈ adjoin F (f '' Set.Iic n), D x ∈ adjoin F (f '' Set.Iic n) := by
  let A := adjoin F (f '' Set.Iio n)
  let E := adjoin F (f '' Set.Iic n)
  have hle : A ≤ E := adjoin_le_iff.mpr ((Set.image_mono Set.Iio_subset_Iic_self).trans (subset_adjoin F _))
  have h0 (c : F) : D (algebraMap F K c) ∈ E := by rw [hc]; exact E.zero_mem
  have hlt : ∀ y ∈ f '' Set.Iio n, D y ∈ E := by
    rintro _ ⟨i, hi, rfl⟩
    exact subset_adjoin F _ ⟨i + 1, hi, hf i⟩
  have hn : f n ∈ E := subset_adjoin F _ ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hd := hD.algebraic_mem hle (hD.adjoin_mem hle h0 hlt) hn hdep
  apply hD.adjoin_mem le_rfl h0
  rintro _ ⟨i, hi, rfl⟩
  rcases (Set.mem_Iic.mp hi).eq_or_lt with rfl | h
  · exact hd
  · exact hlt _ ⟨i, h, rfl⟩

theorem algebraic_after [CharZero F] {D : K → K} (hD : IsDerivative D)
    (hc : ∀ c : F, D (algebraMap F K c) = 0) (hf : ∀ i, f (i + 1) = D (f i))
    (hdep : IsAlgebraic (adjoin F (f '' Set.Iio n)) (f n)) :
    ∀ y ∈ adjoin F (Set.range f), IsAlgebraic (adjoin F (f '' Set.Iio n)) y := by
  have hd := closed_through hD hc hf hdep
  have hmem (i : ℕ) : f i ∈ adjoin F (f '' Set.Iic n) := by
    induction i with
    | zero => exact subset_adjoin F _ ⟨0, Nat.zero_le _, rfl⟩
    | succ i ih => rw [hf]; exact hd _ ih
  have hle : adjoin F (Set.range f) ≤ adjoin F (f '' Set.Iic n) :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr hmem)
  intro y hy
  refine algebraic_adjoin_le (F := F) (S := f '' Set.Iic n) ?_ _ (hle hy)
  rintro _ ⟨i, hi, rfl⟩
  rcases (Set.mem_Iic.mp hi).eq_or_lt with rfl | h
  · exact hdep
  · exact algebraic_of_mem (subset_adjoin F _ ⟨i, h, rfl⟩)

/-- If the jets are algebraic over at most b+1 elements, any element
algebraic over all jets is already algebraic through the b-th jet. -/
theorem truncate_jets [CharZero F] {D : K → K} (hD : IsDerivative D)
    (hc : ∀ c : F, D (algebraMap F K c) = 0) (hf : ∀ i, f (i + 1) = D (f i))
    (hu : IsAlgebraic (adjoin F (Set.range f)) u)
    {b : ℕ} {S : Set K} (hcard : S.encard ≤ ↑(b + 1 : ℕ))
    (hjet : ∀ i ≤ b + 1, IsAlgebraic (adjoin F S) (f i)) :
    IsAlgebraic (adjoin F (f '' Set.Iic b)) u := by
  obtain ⟨i, hi, ha⟩ := dependent_index hcard hjet
  have hle : Set.Iio i ⊆ Set.Iic b := fun _ hj =>
    Set.mem_Iic.mpr (Nat.lt_succ_iff.mp ((Set.mem_Iio.mp hj).trans_le hi))
  exact algebraic_mono (adjoin_le_iff.mpr ((Set.image_mono hle).trans (subset_adjoin F _)))
    (algebraic_descend (algebraic_after hD hc hf ha) hu)

end QS.ActiveClock
