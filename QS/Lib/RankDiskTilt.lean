module

public import QS.Lib.RankDiskRecenter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The tilt law of `RankOneDisk` is the degree-one curl row.

For every `b`, `row 1 0 = K (s' + h + b (s² + K⁻²)) + 2 (τ - I)`: the curl of the linear shape
`(x, z, 0)` at degree zero. Hence `RiccatiOn J` is equivalent to the vanishing of `row 1 0` on
`J`, the `m = 1` case of the rows of `HasRows`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {d : Data}

theorem cfg_potential (i j : ℕ) (h : i + j < 2) : coeff d.potential i j = 0 :=
  highOrder_potential d _ (by rw [degree_single_add_single]; exact h)

theorem cfg_Hu_00 : coeff (du d.potential) 0 0 = 0 :=
  highOrder_du (highOrder_potential d) _ (by rw [degree_single_add_single]; norm_num)

theorem cfg_Hv_00 : coeff (dv d.potential) 0 0 = 0 :=
  highOrder_dv (highOrder_potential d) _ (by rw [degree_single_add_single]; norm_num)

theorem cfg_Hu_10 : coeff (du d.potential) 1 0 = fun l => d.c.h + d.c.b * d.s l ^ 2 := by
  rw [cf_du_potential d 1 0 (by norm_num)]
  simp only [H₂, H₃, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cfg_Hv_01 : coeff (dv d.potential) 0 1 = fun _ => d.c.b := by
  rw [cf_dv_potential d 0 1 (by norm_num)]
  simp only [H₂, H₃, du_add, du_sub, du_mul, du_pow, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_pow, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, du_natCast, dv_natCast, Nat.reduceSub, pow_one, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_pow_three, cf_pow_four, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false]
  try funext l
  try simp
  try ring

theorem cfg_q_00 : coeff d.longitudinal 0 0 = 1 := by
  simp only [Data.longitudinal, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cfg_potential, cfg_Hu_00, cfg_Hv_00, cf_invF_00, cf_invF_10, cf_invF_01]
  try funext l
  try simp
  try ring

theorem cfg_q_10 : coeff d.longitudinal 1 0 = 0 := by
  simp only [Data.longitudinal, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cfg_potential, cfg_Hu_00, cfg_Hv_00, cf_invF_00, cf_invF_10, cf_invF_01]
  try funext l
  try simp
  try ring

theorem cfg_q_01 : coeff d.longitudinal 0 1 = 0 := by
  simp only [Data.longitudinal, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cfg_potential, cfg_Hu_00, cfg_Hv_00, cf_invF_00, cf_invF_10, cf_invF_01]
  try funext l
  try simp
  try ring

theorem cfg_lambda_00 : coeff d.lambda 0 0 = fun _ => d.c.I := by
  simp only [Data.lambda, Data.sources, Data.nextQ]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_degreePart, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cfg_potential, cfg_Hu_00, cfg_Hv_00, cf_invF_00, cf_invF_10, cf_invF_01]
  try funext l
  try simp
  try ring

theorem cfg_E₁U₁_01 (l : ℝ) :
    coeff (d.E₁ U₁) 0 1 l = -(d.c.b * (d.K l)⁻¹) - (d.K l)⁻¹ * (d.K l * d.τ l) + d.c.I := by
  simp only [E₁_eq, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, Xu_N, Xu_L, Xu_T, U₁_N, U₁_L, U₁_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_D, deriv_one_fun, deriv_zero_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cfg_Hu_00, cfg_Hu_10, cfg_Hv_00, cfg_Hv_01, cf_invF_00, cf_invF_10, cf_invF_01, cfg_q_00, cfg_q_10, cfg_q_01, cfg_lambda_00]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply]
  try ring

theorem cfg_E₂U₁_10 (l : ℝ) :
    coeff (d.E₂ U₁) 1 0 l =
      d.K l * (d.c.h + d.c.b * d.s l ^ 2 + deriv d.s l + d.τ l / d.K l) - d.c.I := by
  simp only [E₂_eq, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, Xv_N, Xv_L, Xv_T, U₁_N, U₁_L, U₁_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_D, deriv_one_fun, deriv_zero_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, cfg_Hu_00, cfg_Hu_10, cfg_Hv_00, cfg_Hv_01, cf_invF_00, cf_invF_10, cf_invF_01, cfg_q_00, cfg_q_10, cfg_q_01, cfg_lambda_00]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply]
  try ring

/-- The degree-one curl row. -/
theorem row_one_eq (l : ℝ) :
    d.row 1 0 l = coeff (d.E₂ U₁) 1 0 l - coeff (d.E₁ U₁) 0 1 l := by
  show coeff (degreePart (du (d.E₂ U₁) - dv (d.E₁ U₁)) (1 - 1)) (1 - 1 - 0) 0 l = _
  simp only [Nat.reduceSub]
  rw [cf_degreePart, if_pos rfl, cf_sub, cf_du, cf_dv]
  simp

/-- The tilt law is the vanishing of the degree-one curl row. -/
theorem riccatiOn_of_row_one {J : Set ℝ} (hK : ∀ l ∈ J, d.K l ≠ 0)
    (h : ∀ l ∈ J, d.row 1 0 l = 0) : d.RiccatiOn J := by
  intro l hl
  have e := h l hl
  have hKK : d.K l * (d.K l)⁻¹ = 1 := mul_inv_cancel₀ (hK l hl)
  rw [row_one_eq, cfg_E₂U₁_10, cfg_E₁U₁_01] at e
  rw [div_eq_mul_inv] at e ⊢
  linear_combination (d.K l)⁻¹ * e -
    (d.c.h + d.c.b * d.s l ^ 2 + deriv d.s l + 2 * d.τ l * (d.K l)⁻¹) * hKK

end

end QS.RankDisk
