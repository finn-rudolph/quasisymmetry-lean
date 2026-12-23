module

public import QS.Lib.RankDiskJet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! Low coefficients of the source polynomials of `RankOneDisk` for `b = 0`: the potential and its
two derivatives through degree two, `1/F`, the axial speed `q` and `Λ`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial

noncomputable section

variable (d : Data)

theorem cf_eq_of_highOrder {k : ℕ} {P Q : Poly} (h : HighOrder k (P - Q)) {i j : ℕ}
    (hij : i + j < k) : coeff P i j = coeff Q i j :=
  coeff_eq_of_highOrder_sub h (by rw [degree_single_add_single]; exact hij)

theorem cf_du (P : Poly) (i j : ℕ) : coeff (du P) i j = ((i : ℝ → ℝ) + 1) * coeff P (i + 1) j := by
  rw [coeff, cc_du, coeff, mul_comm, add_right_comm, Finsupp.single_add]
  simp

theorem cf_dv (P : Poly) (i j : ℕ) : coeff (dv P) i j = ((j : ℝ → ℝ) + 1) * coeff P i (j + 1) := by
  rw [coeff, cc_dv, coeff, mul_comm, add_assoc, Finsupp.single_add]
  simp

/-- The cubic part of the potential. -/
def H₃ : Poly :=
  scalar (d.c.a₃ / 6) * u ^ 3 + scalar (d.c.d₃ / 2) * u ^ 2 * (v - axial d.s * u) +
    scalar (d.c.e / 2) * u * (v - axial d.s * u) ^ 2 + scalar (d.c.j / 6) * (v - axial d.s * u) ^ 3

theorem highOrder_potential_sub₃ : HighOrder 4 (d.potential - H₂ d - H₃ d) := by
  have hy := highOrder_y d
  have e : d.potential - H₂ d - H₃ d = ∑ m ∈ Finset.Icc 4 5, ∑ i ∈ Finset.range (m + 1),
      scalar (d.c.higher (m - i) i) * u ^ (m - i) * (v - axial d.s * u) ^ i := by
    simp only [Data.potential, H₂, H₃]
    ring
  rw [e]
  refine HighOrder.sum _ fun m hm => HighOrder.sum _ fun i hi => ?_
  rw [Finset.mem_Icc] at hm
  rw [Finset.mem_range] at hi
  exact (((highOrder_u_pow (m - i)).mul_left _).mul (hy.pow i)).of_le (by omega)

/-- The coefficient rules used for every stage. -/
theorem cf_pow_two (P : Poly) : P ^ 2 = P * P := sq P
theorem cf_pow_three (P : Poly) : P ^ 3 = P * P * P := by ring


theorem cf_du_potential (i j : ℕ) (hij : i + j ≤ 2) :
    coeff (du d.potential) i j = coeff (du (H₂ d + H₃ d)) i j := by
  refine cf_eq_of_highOrder (k := 3) ?_ (by omega)
  have := highOrder_du (highOrder_potential_sub₃ d)
  rwa [du_sub, du_sub, sub_sub, ← du_add] at this

theorem cf_dv_potential (i j : ℕ) (hij : i + j ≤ 2) :
    coeff (dv d.potential) i j = coeff (dv (H₂ d + H₃ d)) i j := by
  refine cf_eq_of_highOrder (k := 3) ?_ (by omega)
  have := highOrder_dv (highOrder_potential_sub₃ d)
  rwa [dv_sub, dv_sub, sub_sub, ← dv_add] at this

theorem cf_pow_four (P : Poly) : P ^ 4 = P * P * P * P := by ring

theorem cf_invF_00 : coeff Data.invF 0 0 = 1 := by
  simp only [Data.invF, Finset.sum_range_succ, Finset.sum_range_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one]
  try funext l
  try simp
  try norm_num

theorem cf_invF_10 : coeff Data.invF 1 0 = -2 := by
  simp only [Data.invF, Finset.sum_range_succ, Finset.sum_range_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one]
  try funext l
  try simp
  try norm_num

theorem cf_invF_01 : coeff Data.invF 0 1 = 0 := by
  simp only [Data.invF, Finset.sum_range_succ, Finset.sum_range_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one]
  try funext l
  try simp
  try norm_num

theorem cf_invF_20 : coeff Data.invF 2 0 = 3 := by
  simp only [Data.invF, Finset.sum_range_succ, Finset.sum_range_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one]
  try funext l
  try simp
  try norm_num

theorem cf_invF_11 : coeff Data.invF 1 1 = 0 := by
  simp only [Data.invF, Finset.sum_range_succ, Finset.sum_range_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one]
  try funext l
  try simp
  try norm_num

theorem cf_invF_02 : coeff Data.invF 0 2 = 0 := by
  simp only [Data.invF, Finset.sum_range_succ, Finset.sum_range_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one]
  try funext l
  try simp
  try norm_num


variable {d}

section b0

variable (hb : d.c.b = 0)
include hb

theorem cf_potential (i j : ℕ) (hij : i + j ≤ 2) :
    coeff d.potential i j = if i = 2 ∧ j = 0 then (fun _ : ℝ => d.c.h / 2) else 0 := by
  rw [cf_eq_of_highOrder (highOrder_potential_sub d) (by omega)]
  simp only [H₂, hb, zero_div, cf_add, cf_pow_two]
  obtain ⟨hi, hj⟩ : i ≤ 2 ∧ j ≤ 2 := ⟨by omega, by omega⟩
  interval_cases i <;> interval_cases j <;> first | omega |
    simp [cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_add, cf_sub,
      cf_scalar, cf_axial, cf_u, cf_v, const_zero_fun]

theorem cf_Hu_00 : coeff (du d.potential) 0 0 = 0 := by
  rw [cf_du_potential d 0 0 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hu_10 : coeff (du d.potential) 1 0 = fun _ => d.c.h := by
  rw [cf_du_potential d 1 0 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hu_01 : coeff (du d.potential) 0 1 = 0 := by
  rw [cf_du_potential d 0 1 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hu_20 : coeff (du d.potential) 2 0 = fun l => d.c.a₃ / 2 - 3 / 2 * d.c.d₃ * d.s l + 3 / 2 * d.c.e * d.s l ^ 2 - 1 / 2 * d.c.j * d.s l ^ 3 := by
  rw [cf_du_potential d 2 0 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hu_11 : coeff (du d.potential) 1 1 = fun l => d.c.d₃ - 2 * d.c.e * d.s l + d.c.j * d.s l ^ 2 := by
  rw [cf_du_potential d 1 1 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hu_02 : coeff (du d.potential) 0 2 = fun l => d.c.e / 2 - d.c.j / 2 * d.s l := by
  rw [cf_du_potential d 0 2 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hv_00 : coeff (dv d.potential) 0 0 = 0 := by
  rw [cf_dv_potential d 0 0 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hv_10 : coeff (dv d.potential) 1 0 = 0 := by
  rw [cf_dv_potential d 1 0 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hv_01 : coeff (dv d.potential) 0 1 = 0 := by
  rw [cf_dv_potential d 0 1 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hv_20 : coeff (dv d.potential) 2 0 = fun l => d.c.d₃ / 2 - d.c.e * d.s l + d.c.j / 2 * d.s l ^ 2 := by
  rw [cf_dv_potential d 2 0 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hv_11 : coeff (dv d.potential) 1 1 = fun l => d.c.e - d.c.j * d.s l := by
  rw [cf_dv_potential d 1 1 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_Hv_02 : coeff (dv d.potential) 0 2 = fun _ => d.c.j / 2 := by
  rw [cf_dv_potential d 0 2 (by norm_num)]
  simp only [H₂, H₃, hb, zero_div, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cf_q_00 : coeff d.longitudinal 0 0 = 1 := by
  simp only [Data.longitudinal, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cf_potential hb, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02]
  try funext l
  try simp
  try ring

theorem cf_q_10 : coeff d.longitudinal 1 0 = 0 := by
  simp only [Data.longitudinal, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cf_potential hb, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02]
  try funext l
  try simp
  try ring

theorem cf_q_01 : coeff d.longitudinal 0 1 = 0 := by
  simp only [Data.longitudinal, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cf_potential hb, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02]
  try funext l
  try simp
  try ring

theorem cf_q_20 : coeff d.longitudinal 2 0 = fun _ => d.c.P * d.c.h / 2 := by
  simp only [Data.longitudinal, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cf_potential hb, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02]
  try funext l
  try simp
  try ring

theorem cf_q_11 : coeff d.longitudinal 1 1 = 0 := by
  simp only [Data.longitudinal, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cf_potential hb, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02]
  try funext l
  try simp
  try ring

theorem cf_q_02 : coeff d.longitudinal 0 2 = 0 := by
  simp only [Data.longitudinal, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cf_potential hb, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02]
  try funext l
  try simp
  try ring

theorem cf_lambda_00 : coeff d.lambda 0 0 = fun _ => d.c.I := by
  simp only [Data.lambda, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cf_potential hb, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02]
  try funext l
  try simp
  try ring

theorem cf_lambda_10 : coeff d.lambda 1 0 = fun _ => 2 * d.c.P / 3 := by
  simp only [Data.lambda, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cf_potential hb, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02]
  try funext l
  try simp
  try ring

theorem cf_lambda_01 : coeff d.lambda 0 1 = 0 := by
  simp only [Data.lambda, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cf_potential hb, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02]
  try funext l
  try simp
  try ring

end b0

end

end QS.RankDisk
