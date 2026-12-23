module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! Degree of a determinant with row and column weights. Replacing a
column by a linear combination changes the determinant by precisely
the coefficient on that column. Its degree can be deducted again.
All of this takes place over a polynomial ring, before specialization. -/

public section
namespace QS.ClockProfile
open Polynomial Matrix

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem weighted (A : Matrix ι ι (Polynomial R)) (r c : ι → ℕ) {n : ℕ}
    (entry : ∀ i j, A i j ≠ 0 → (A i j).natDegree + c j ≤ r i)
    (bound : ∑ i, r i ≤ n + ∑ j, c j) : A.det.natDegree ≤ n := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ?_
  by_cases h : ∃ i, A (σ i) i = 0
  · obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (f := fun j => A (σ j) j) (Finset.mem_univ i) hi,natDegree_zero]
    exact Nat.zero_le _
  push Not at h
  refine (natDegree_prod_le Finset.univ (fun i => A (σ i) i)).trans ?_
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => entry (σ i) i (h i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp σ r] at he
  exact Nat.le_of_add_le_add_right (he.trans bound)

theorem replace_bound [IsDomain R] (A : Matrix ι ι (Polynomial R)) (j : ι)
    (v : ι → Polynomial R) {k n : ℕ} (hj : v j ≠ 0) (hk : k ≤ (v j).natDegree)
    (h : (A.updateCol j (fun i => ∑ l, v l • A i l)).det.natDegree ≤ n+k) :
    A.det.natDegree ≤ n := by
  by_cases ha : A.det = 0
  · simp [ha]
  rw [det_updateCol_sum,smul_eq_mul,natDegree_mul hj ha] at h
  omega

end QS.ClockProfile
