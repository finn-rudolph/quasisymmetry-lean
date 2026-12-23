module

public import QS.Lib.RankRowsJet3
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! **Coefficients of degree four** of the binary polynomials `QS.Pressure.Poly`: the product
rules `cf_mul_40`, `cf_mul_31`, `cf_mul_22`, `cf_mul_13`, `cf_mul_04` (from the degree-three
rules through `du`, `dv`), and the potential as the exact sum `H₂ + H₃ + H₄ + H₅` (it stops at
degree five). Valid for any rank-one data. -/

@[expose] public section

namespace QS.RankRows

open QS.Pressure QS.RankOne MvPolynomial QS.RankDisk

noncomputable section

set_option linter.unusedSimpArgs false

theorem cf_mul_31 (P Q : Poly) : coeff (P * Q) 3 1 =
    coeff P 3 1 * coeff Q 0 0 + coeff P 2 1 * coeff Q 1 0 + coeff P 1 1 * coeff Q 2 0 +
      coeff P 0 1 * coeff Q 3 0 + coeff P 3 0 * coeff Q 0 1 + coeff P 2 0 * coeff Q 1 1 +
      coeff P 1 0 * coeff Q 2 1 + coeff P 0 0 * coeff Q 3 1 := by
  have h := cf_dv (P * Q) 3 0
  rw [dv_mul, cf_add, cf_mul_30, cf_mul_30] at h
  simp only [cf_dv, Nat.reduceAdd] at h
  funext l
  have hl := congrFun h l
  simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.one_apply,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hl ⊢
  linear_combination (-1 : ℝ) * hl

theorem cf_mul_13 (P Q : Poly) : coeff (P * Q) 1 3 =
    coeff P 1 3 * coeff Q 0 0 + coeff P 1 2 * coeff Q 0 1 + coeff P 1 1 * coeff Q 0 2 +
      coeff P 1 0 * coeff Q 0 3 + coeff P 0 3 * coeff Q 1 0 + coeff P 0 2 * coeff Q 1 1 +
      coeff P 0 1 * coeff Q 1 2 + coeff P 0 0 * coeff Q 1 3 := by
  have h := cf_du (P * Q) 0 3
  rw [du_mul, cf_add, cf_mul_03, cf_mul_03] at h
  simp only [cf_du, Nat.reduceAdd] at h
  funext l
  have hl := congrFun h l
  simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.one_apply,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hl ⊢
  linear_combination (-1 : ℝ) * hl

theorem cf_mul_22 (P Q : Poly) : coeff (P * Q) 2 2 =
    coeff P 2 2 * coeff Q 0 0 + coeff P 1 2 * coeff Q 1 0 + coeff P 0 2 * coeff Q 2 0 +
      coeff P 2 1 * coeff Q 0 1 + coeff P 1 1 * coeff Q 1 1 + coeff P 0 1 * coeff Q 2 1 +
      coeff P 2 0 * coeff Q 0 2 + coeff P 1 0 * coeff Q 1 2 + coeff P 0 0 * coeff Q 2 2 := by
  have h := cf_dv (P * Q) 2 1
  rw [dv_mul, cf_add, cf_mul_21, cf_mul_21] at h
  simp only [cf_dv, Nat.reduceAdd] at h
  funext l
  have hl := congrFun h l
  simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.one_apply,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hl ⊢
  linear_combination (-1 / 2 : ℝ) * hl

theorem cf_mul_40 (P Q : Poly) : coeff (P * Q) 4 0 =
    coeff P 4 0 * coeff Q 0 0 + coeff P 3 0 * coeff Q 1 0 + coeff P 2 0 * coeff Q 2 0 +
      coeff P 1 0 * coeff Q 3 0 + coeff P 0 0 * coeff Q 4 0 := by
  have h := cf_du (P * Q) 3 0
  rw [du_mul, cf_add, cf_mul_30, cf_mul_30] at h
  simp only [cf_du, Nat.reduceAdd] at h
  funext l
  have hl := congrFun h l
  simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.one_apply,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hl ⊢
  linear_combination (-1 / 4 : ℝ) * hl

theorem cf_mul_04 (P Q : Poly) : coeff (P * Q) 0 4 =
    coeff P 0 4 * coeff Q 0 0 + coeff P 0 3 * coeff Q 0 1 + coeff P 0 2 * coeff Q 0 2 +
      coeff P 0 1 * coeff Q 0 3 + coeff P 0 0 * coeff Q 0 4 := by
  have h := cf_dv (P * Q) 0 3
  rw [dv_mul, cf_add, cf_mul_03, cf_mul_03] at h
  simp only [cf_dv, Nat.reduceAdd] at h
  funext l
  have hl := congrFun h l
  simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.one_apply,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at hl ⊢
  linear_combination (-1 / 4 : ℝ) * hl

variable (d : Data)

/-- The quintic part of the potential. -/
def H₅ : Poly :=
  ∑ i ∈ Finset.range 6, scalar (d.c.higher (5 - i) i) * u ^ (5 - i) * (v - axial d.s * u) ^ i

/-- The potential stops at degree five. -/
theorem potential_eq : d.potential = H₂ d + H₃ d + H₄ d + H₅ d := by
  simp only [Data.potential, H₂, H₃, H₄, H₅, Finset.sum_Icc_succ_top (show 4 ≤ 5 by norm_num),
    Finset.Icc_self, Finset.sum_singleton]
  ring

end

end QS.RankRows
