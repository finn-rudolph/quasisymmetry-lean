module

public import QS.Lib.RankDiskSources
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The degree-two shape of `RankOneDisk` for `b = 0`, coefficient by coefficient.

`before 2 = (x + n, z - ℓ, -w)` with the tangent, normal and binormal solves `w`, `n`, `ℓ` of
`triangular 2`. Every coefficient is computed as a function of `l`, with the earlier solves
kept as atoms `coeff (w₂ d) i j`, `coeff (n₂ d) i j` and their `deriv`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The linear shape `(x, z, 0)`. -/
def U₁ : Triple := ⟨u, v, 0⟩

/-- Tangent solve at degree two. -/
def w₂ (d : Data) : Poly :=
  scalar (1 / ((2 : ℕ) : ℝ)) * degreePart (u * d.E₁ U₁ + v * d.E₂ U₁) 2

def V₂ (d : Data) : Triple := ⟨u, v, 0 - w₂ d⟩

/-- Normal solve at degree two. -/
def n₂ (d : Data) : Poly := scalar (1 / 2) * degreePart (d.normResidual (V₂ d)) 2

def Z₂ (d : Data) : Triple := ⟨u + n₂ d, v, 0 - w₂ d⟩

/-- Binormal solve at degree two. -/
def l₂ (d : Data) : Poly := integralV (degreePart (d.areaResidual (Z₂ d)) (2 - 1))

theorem U₁_N : U₁.N = u := rfl
theorem U₁_L : U₁.L = v := rfl
theorem U₁_T : U₁.T = 0 := rfl

variable {d : Data}

theorem V₂_N (d : Data) : (V₂ d).N = u := rfl
theorem V₂_L (d : Data) : (V₂ d).L = v := rfl
theorem V₂_T (d : Data) : (V₂ d).T = 0 - w₂ d := rfl
theorem Z₂_N (d : Data) : (Z₂ d).N = u + n₂ d := rfl
theorem Z₂_L (d : Data) : (Z₂ d).L = v := rfl
theorem Z₂_T (d : Data) : (Z₂ d).T = 0 - w₂ d := rfl

theorem deriv_neg_fun (f : ℝ → ℝ) : deriv (-f) = -deriv f := by
  funext x; exact deriv.neg

theorem cf_scalar_mul (r : ℝ) (P : Poly) (i j : ℕ) :
    coeff (scalar r * P) i j = (fun _ : ℝ => r) * coeff P i j := by
  rw [coeff, scalar, axial, MvPolynomial.coeff_C_mul]; rfl

theorem cf_w₂_of_ne {i j : ℕ} (h : i + j ≠ 2) : coeff (w₂ d) i j = 0 := by
  rw [w₂, cf_scalar_mul, cf_degreePart, if_neg h, mul_zero]

theorem cf_n₂_of_ne {i j : ℕ} (h : i + j ≠ 2) : coeff (n₂ d) i j = 0 := by
  rw [n₂, cf_scalar_mul, cf_degreePart, if_neg h, mul_zero]

theorem cf_l₂_of_ne {i j : ℕ} (h : i + j ≠ 2) : coeff (l₂ d) i j = 0 := by
  rcases j with _ | j
  · exact cf_integralV_zero _ _
  · rw [l₂, cf_integralV_succ, cf_degreePart, if_neg (by omega)]
    funext l
    simp

theorem before_two_N (d : Data) : (d.before 2).N = u + n₂ d := rfl
theorem before_two_L (d : Data) : (d.before 2).L = v - l₂ d := rfl
theorem before_two_T (d : Data) : (d.before 2).T = 0 - w₂ d := rfl

theorem cf_l₂_20 : coeff (l₂ d) 2 0 = 0 := cf_integralV_zero _ _

theorem deriv_one_add_two_mul (f : ℝ → ℝ) : deriv (1 + 2 * f) = 2 * deriv f := by
  funext x
  change deriv (fun y => 1 + 2 * f y) x = 2 * deriv f x
  rw [deriv_const_add, deriv_const_mul_field]

section b0

variable (hb : d.c.b = 0)
include hb

/-! ### The tangent solve -/

theorem cf_E₁U₁_10 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (d.E₁ U₁) 1 0 l = -(d.L₀ l * (d.K l)⁻¹) := by
  simp only [E₁_eq, E₂_eq, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, Xu_N, Xu_L, Xu_T, Xv_N, Xv_L, Xv_T, U₁_N, U₁_L, U₁_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try field_simp
  try ring

theorem cf_E₁U₁_01 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (d.E₁ U₁) 0 1 l = d.c.I - d.τ l := by
  simp only [E₁_eq, E₂_eq, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, Xu_N, Xu_L, Xu_T, Xv_N, Xv_L, Xv_T, U₁_N, U₁_L, U₁_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try field_simp
  try ring

theorem cf_E₂U₁_10 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (d.E₂ U₁) 1 0 l = d.K l * (d.c.h + deriv d.s l) + d.τ l - d.c.I := by
  simp only [E₁_eq, E₂_eq, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, Xu_N, Xu_L, Xu_T, Xv_N, Xv_L, Xv_T, U₁_N, U₁_L, U₁_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try field_simp
  try ring

theorem cf_E₂U₁_01 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (d.E₂ U₁) 0 1 l = d.K l * d.L₀ l := by
  simp only [E₁_eq, E₂_eq, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, Xu_N, Xu_L, Xu_T, Xv_N, Xv_L, Xv_T, U₁_N, U₁_L, U₁_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try field_simp
  try ring

theorem cf_w₂_20 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (w₂ d) 2 0 l = -(1 / 2) * (d.L₀ l * (d.K l)⁻¹) := by
  simp only [w₂, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, cf_E₁U₁_10 hb l hK, cf_E₁U₁_01 hb l hK, cf_E₂U₁_10 hb l hK, cf_E₂U₁_01 hb l hK]
  try field_simp
  try ring

theorem cf_w₂_11 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (w₂ d) 1 1 l = 1 / 2 * (d.K l * (d.c.h + deriv d.s l)) := by
  simp only [w₂, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, cf_E₁U₁_10 hb l hK, cf_E₁U₁_01 hb l hK, cf_E₂U₁_10 hb l hK, cf_E₂U₁_01 hb l hK]
  try field_simp
  try ring

theorem cf_w₂_02 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (w₂ d) 0 2 l = 1 / 2 * (d.K l * d.L₀ l) := by
  simp only [w₂, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, cf_E₁U₁_10 hb l hK, cf_E₁U₁_01 hb l hK, cf_E₂U₁_10 hb l hK, cf_E₂U₁_01 hb l hK]
  try field_simp
  try ring

theorem cf_n₂_20 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (n₂ d) 2 0 l = 1 / 2 * (d.L₀ l ^ 2 * (d.K l)⁻¹ + d.K l * (d.c.h + deriv d.s l + d.τ l * (d.K l)⁻¹) ^ 2 - 2 + d.c.P * d.c.h) - deriv (coeff (w₂ d) 2 0) l - (d.c.h + deriv d.s l) * coeff (w₂ d) 1 1 l := by
  simp only [n₂, Data.normResidual, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, V₂_N, V₂_L, V₂_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb, cf_w₂_of_ne, cf_du (w₂ d), cf_dv (w₂ d)]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try field_simp
  try ring

theorem cf_n₂_11 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (n₂ d) 1 1 l = d.L₀ l * d.τ l + d.K l * (d.c.h + deriv d.s l + d.τ l * (d.K l)⁻¹) * d.L₀ l - deriv (coeff (w₂ d) 1 1) l - 2 * (d.c.h + deriv d.s l) * coeff (w₂ d) 0 2 l := by
  simp only [n₂, Data.normResidual, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, V₂_N, V₂_L, V₂_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb, cf_w₂_of_ne, cf_du (w₂ d), cf_dv (w₂ d)]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try field_simp
  try ring

theorem cf_n₂_02 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (n₂ d) 0 2 l = 1 / 2 * (d.K l * d.τ l ^ 2) + 1 / 2 * (d.K l * d.L₀ l ^ 2) - deriv (coeff (w₂ d) 0 2) l := by
  simp only [n₂, Data.normResidual, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, V₂_N, V₂_L, V₂_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb, cf_w₂_of_ne, cf_du (w₂ d), cf_dv (w₂ d)]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try field_simp
  try ring

/-! ### The binormal solve -/

theorem cf_areaZ_10 : coeff (d.areaResidual (Z₂ d)) 1 0 = 1 + 2 * coeff (n₂ d) 2 0 := by
  simp only [Data.areaResidual, det, Xu_N, Xu_L, Xu_T, Xv_N, Xv_L, Xv_T, velocity_N, velocity_L, velocity_T, advect_eq, Z₂_N, Z₂_L, Z₂_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb, cf_w₂_of_ne, cf_du (w₂ d), cf_dv (w₂ d), cf_n₂_of_ne, cf_du (n₂ d), cf_dv (n₂ d)]
  try funext l
  try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try ring

theorem cf_areaZ_01 : coeff (d.areaResidual (Z₂ d)) 0 1 = coeff (n₂ d) 1 1 := by
  simp only [Data.areaResidual, det, Xu_N, Xu_L, Xu_T, Xv_N, Xv_L, Xv_T, velocity_N, velocity_L, velocity_T, advect_eq, Z₂_N, Z₂_L, Z₂_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb, cf_w₂_of_ne, cf_du (w₂ d), cf_dv (w₂ d), cf_n₂_of_ne, cf_du (n₂ d), cf_dv (n₂ d)]
  try funext l
  try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try ring

theorem cf_l₂_11 : coeff (l₂ d) 1 1 = 1 + 2 * coeff (n₂ d) 2 0 := by
  have e : coeff (l₂ d) 1 1 = fun l => coeff (degreePart (d.areaResidual (Z₂ d)) (2 - 1)) 1 0 l /
      (((0 : ℕ) : ℝ) + 1) := cf_integralV_succ _ 1 0
  rw [e, cf_degreePart, if_pos (by norm_num), cf_areaZ_10 hb]
  funext l
  simp

theorem cf_l₂_02 : coeff (l₂ d) 0 2 = fun l => coeff (n₂ d) 1 1 l / 2 := by
  have e : coeff (l₂ d) 0 2 = fun l => coeff (degreePart (d.areaResidual (Z₂ d)) (2 - 1)) 0 1 l /
      (((1 : ℕ) : ℝ) + 1) := cf_integralV_succ _ 0 1
  rw [e, cf_degreePart, if_pos (by norm_num), cf_areaZ_01 hb]
  funext l
  norm_num

/-! ### The two coefficients of the curl row -/

theorem cf_E₁B_02 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (d.E₁ (d.before 2)) 0 2 l = (d.K l)⁻¹ * (deriv (coeff (n₂ d) 0 2) l - d.c.j / 2 - d.L₀ l * coeff (n₂ d) 0 2 l + d.K l * d.τ l * coeff (n₂ d) 1 1 l / 2 - d.K l * coeff (w₂ d) 0 2 l - d.K l * d.τ l * coeff (n₂ d) 1 1 l) - d.K l * d.L₀ l * (1 + 2 * coeff (n₂ d) 2 0 l) := by
  simp only [E₁_eq, E₂_eq, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, Xu_N, Xu_L, Xu_T, Xv_N, Xv_L, Xv_T, before_two_N, before_two_L, before_two_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb, cf_w₂_of_ne, cf_du (w₂ d), cf_dv (w₂ d), cf_n₂_of_ne, cf_du (n₂ d), cf_dv (n₂ d), cf_l₂_of_ne, cf_l₂_20, cf_l₂_11 hb, cf_l₂_02 hb, cf_du (l₂ d), cf_dv (l₂ d), deriv_one_add_two_mul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try field_simp
  try ring

theorem cf_E₂B_11 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (d.E₂ (d.before 2)) 1 1 l = (d.K l)⁻¹ * (-(2 * d.L₀ l * coeff (n₂ d) 0 2 l) - d.K l * d.τ l * coeff (n₂ d) 1 1 l) + d.K l * ((-(2 * deriv (coeff (n₂ d) 2 0) l) + (d.c.d₃ - 2 * d.c.e * d.s l + d.c.j * d.s l ^ 2) - (d.c.h + deriv d.s l) * coeff (n₂ d) 1 1 l - d.L₀ l * (1 + 2 * coeff (n₂ d) 2 0 l) + d.τ l * (d.K l)⁻¹ * coeff (n₂ d) 1 1 l) - (d.c.h + deriv d.s l + d.τ l * (d.K l)⁻¹) * coeff (n₂ d) 1 1 l - d.L₀ l * (1 + 2 * coeff (n₂ d) 2 0 l)) + 2 * coeff (w₂ d) 0 2 l := by
  simp only [E₁_eq, E₂_eq, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, Xu_N, Xu_L, Xu_T, Xv_N, Xv_L, Xv_T, before_two_N, before_two_L, before_two_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb, cf_w₂_of_ne, cf_du (w₂ d), cf_dv (w₂ d), cf_n₂_of_ne, cf_du (n₂ d), cf_dv (n₂ d), cf_l₂_of_ne, cf_l₂_20, cf_l₂_11 hb, cf_l₂_02 hb, cf_du (l₂ d), cf_dv (l₂ d), deriv_one_add_two_mul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  try field_simp
  try ring

theorem curl_two_one (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (d.E₂ (d.before 2)) 1 1 l - 2 * coeff (d.E₁ (d.before 2)) 0 2 l =
      -(2 * d.K l * deriv (coeff (n₂ d) 2 0) l) + d.K l * (d.c.d₃ - 2 * d.c.e * d.s l + d.c.j * d.s l ^ 2) - 2 * d.K l * (d.c.h + deriv d.s l) * coeff (n₂ d) 1 1 l + 4 * coeff (w₂ d) 0 2 l -
        2 * (d.K l)⁻¹ * deriv (coeff (n₂ d) 0 2) l + d.c.j * (d.K l)⁻¹ := by
  rw [cf_E₁B_02 hb l hK, cf_E₂B_11 hb l hK]
  field_simp
  ring

end b0

end

end QS.RankDisk
