module

public import QS.Lib.RankDiskSources
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! **Coefficients of degree three** of the binary polynomials `QS.Pressure.Poly`, extending the
degree-two calculus (`RankDiskJet`): the product rules `cf_mul_30`, `cf_mul_21`, `cf_mul_12`,
`cf_mul_03` (from the degree-two rules through `du`, `dv`), and the truncation of the
potential through degree four (`H₄`, `cf_du_potential₄`, `cf_dv_potential₄`). Valid for any
rank-one data. -/

@[expose] public section

namespace QS.RankRows

open QS.Pressure QS.RankOne MvPolynomial QS.RankDisk

noncomputable section

theorem cf_mul_21 (P Q : Poly) : coeff (P * Q) 2 1 =
    coeff P 2 1 * coeff Q 0 0 + coeff P 1 1 * coeff Q 1 0 + coeff P 0 1 * coeff Q 2 0 +
      coeff P 2 0 * coeff Q 0 1 + coeff P 1 0 * coeff Q 1 1 + coeff P 0 0 * coeff Q 2 1 := by
  have h := cf_dv (P * Q) 2 0
  rw [dv_mul, cf_add, cf_mul_20, cf_mul_20] at h
  simp only [cf_dv, Nat.cast_zero, zero_add, one_mul] at h
  rw [← h]
  ring

theorem cf_mul_12 (P Q : Poly) : coeff (P * Q) 1 2 =
    coeff P 1 2 * coeff Q 0 0 + coeff P 1 1 * coeff Q 0 1 + coeff P 1 0 * coeff Q 0 2 +
      coeff P 0 2 * coeff Q 1 0 + coeff P 0 1 * coeff Q 1 1 + coeff P 0 0 * coeff Q 1 2 := by
  have h := cf_du (P * Q) 0 2
  rw [du_mul, cf_add, cf_mul_02, cf_mul_02] at h
  simp only [cf_du, Nat.cast_zero, zero_add, one_mul] at h
  rw [← h]
  ring

theorem cf_mul_30 (P Q : Poly) : coeff (P * Q) 3 0 =
    coeff P 3 0 * coeff Q 0 0 + coeff P 2 0 * coeff Q 1 0 + coeff P 1 0 * coeff Q 2 0 +
      coeff P 0 0 * coeff Q 3 0 := by
  have h := cf_du (P * Q) 2 0
  rw [du_mul, cf_add, cf_mul_20, cf_mul_20] at h
  simp only [cf_du, Nat.reduceAdd] at h
  funext l
  have hl := congrFun h l
  simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.one_apply,
    Nat.cast_ofNat, Nat.cast_one] at hl ⊢
  linear_combination (-1 / 3 : ℝ) * hl

theorem cf_mul_03 (P Q : Poly) : coeff (P * Q) 0 3 =
    coeff P 0 3 * coeff Q 0 0 + coeff P 0 2 * coeff Q 0 1 + coeff P 0 1 * coeff Q 0 2 +
      coeff P 0 0 * coeff Q 0 3 := by
  have h := cf_dv (P * Q) 0 2
  rw [dv_mul, cf_add, cf_mul_02, cf_mul_02] at h
  simp only [cf_dv, Nat.reduceAdd] at h
  funext l
  have hl := congrFun h l
  simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.one_apply,
    Nat.cast_ofNat, Nat.cast_one] at hl ⊢
  linear_combination (-1 / 3 : ℝ) * hl

variable (d : Data)

/-- The quartic part of the potential. -/
def H₄ : Poly :=
  ∑ i ∈ Finset.range 5, scalar (d.c.higher (4 - i) i) * u ^ (4 - i) * (v - axial d.s * u) ^ i

theorem highOrder_potential_sub₄ : HighOrder 5 (d.potential - H₂ d - H₃ d - H₄ d) := by
  have hy := highOrder_y d
  have e : d.potential - H₂ d - H₃ d - H₄ d = ∑ i ∈ Finset.range (5 + 1),
      scalar (d.c.higher (5 - i) i) * u ^ (5 - i) * (v - axial d.s * u) ^ i := by
    simp only [Data.potential, H₂, H₃, H₄, Finset.sum_Icc_succ_top (show 4 ≤ 5 by norm_num),
      Finset.Icc_self, Finset.sum_singleton]
    ring
  rw [e]
  refine HighOrder.sum _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact (((highOrder_u_pow (5 - i)).mul_left _).mul (hy.pow i)).of_le (by omega)

theorem cf_potential₄ (i j : ℕ) (hij : i + j ≤ 4) :
    coeff d.potential i j = coeff (H₂ d + H₃ d + H₄ d) i j := by
  refine cf_eq_of_highOrder (k := 5) ?_ (by omega)
  have := highOrder_potential_sub₄ d
  rwa [sub_sub, sub_sub, ← add_assoc] at this

theorem cf_du_potential₄ (i j : ℕ) (hij : i + j ≤ 3) :
    coeff (du d.potential) i j = coeff (du (H₂ d + H₃ d + H₄ d)) i j := by
  refine cf_eq_of_highOrder (k := 4) ?_ (by omega)
  have := highOrder_du (highOrder_potential_sub₄ d)
  rwa [du_sub, du_sub, du_sub, sub_sub, sub_sub, ← du_add, ← du_add, ← add_assoc] at this

theorem cf_dv_potential₄ (i j : ℕ) (hij : i + j ≤ 3) :
    coeff (dv d.potential) i j = coeff (dv (H₂ d + H₃ d + H₄ d)) i j := by
  refine cf_eq_of_highOrder (k := 4) ?_ (by omega)
  have := highOrder_dv (highOrder_potential_sub₄ d)
  rwa [dv_sub, dv_sub, dv_sub, sub_sub, sub_sub, ← dv_add, ← dv_add, ← add_assoc] at this

end

end QS.RankRows
