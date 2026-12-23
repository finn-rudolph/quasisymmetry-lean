module

public import QS.Lib.RankRowsJet4

/-! The inverse metric factor through degree four, shared by gauges L and V.
Its coefficients are independent of the disk data. -/

public section

namespace QS.RankRows

open QS.Pressure QS.RankOne QS.RankDisk

private theorem invF_coeff (i j : ℕ) :
    coeff Data.invF i j =
      if i < 5 ∧ j = 0 then fun _ : ℝ => (-1 : ℝ)^i * (i + 1) else 0 := by
  classical
  have hp (n : ℕ) (r : ℝ) :
      coeff (scalar r * u ^ n) i j = if n = i ∧ j = 0 then (fun _ : ℝ => r) else 0 := by
    have he : Finsupp.single (0 : Fin 2) n = Finsupp.single 0 i + Finsupp.single 1 j ↔
        n = i ∧ j = 0 := by
      constructor
      · intro h
        have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
        have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) h
        simp at h0 h1
        exact ⟨h0, h1.symm⟩
      · rintro ⟨rfl, rfl⟩
        simp
    rw [coeff, scalar, axial, u, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    simp only [he]
  rw [Data.invF, coeff, MvPolynomial.coeff_sum]
  change ∑ n ∈ Finset.range 5, coeff (scalar ((-1 : ℝ) ^ n * (n + 1)) * u ^ n) i j = _
  simp_rw [hp]
  by_cases hj : j = 0 <;> simp [hj]

theorem cf_invF_30 : coeff Data.invF 3 0 = fun _ => -4 := by
  rw [invF_coeff]
  norm_num

theorem cf_invF_40 : coeff Data.invF 4 0 = fun _ => 5 := by
  rw [invF_coeff]
  norm_num

theorem cf_invF_21 : coeff Data.invF 2 1 = 0 := by rw [invF_coeff, ite_eq_right (by decide)]
theorem cf_invF_12 : coeff Data.invF 1 2 = 0 := by rw [invF_coeff, ite_eq_right (by decide)]
theorem cf_invF_03 : coeff Data.invF 0 3 = 0 := by rw [invF_coeff, ite_eq_right (by decide)]
theorem cf_invF_31 : coeff Data.invF 3 1 = 0 := by rw [invF_coeff, ite_eq_right (by decide)]
theorem cf_invF_22 : coeff Data.invF 2 2 = 0 := by rw [invF_coeff, ite_eq_right (by decide)]
theorem cf_invF_13 : coeff Data.invF 1 3 = 0 := by rw [invF_coeff, ite_eq_right (by decide)]
theorem cf_invF_04 : coeff Data.invF 0 4 = 0 := by rw [invF_coeff, ite_eq_right (by decide)]

end QS.RankRows
