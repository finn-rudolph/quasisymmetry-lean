module

public import QS.Lib.RankDiskRiccati
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! **The row `R₂₀` of the rank-one recursion for `b = 0`** (`QS.RankOne.Data.row 2 0`), in closed
form.

* `row_two_zero`: `R₂₀ = 2 E₂(before 2)₂₀ - E₁(before 2)₁₁ + 2K Df₂` (`change_coeff` at
  `i = 0`; for `b = 0` the free change of the first column is `2K Df₂`).
* `cf_E₂B_20`, `cf_E₁B_11`: the two curl coefficients of `before 2` in the coefficient variables
  (`RankDiskRecenter`).
* `row_two_zero_closed`: on an open set where the data are regular and the tilt law holds,
  `R₂₀ = 2K Df₂ + initialTwoZero d`, a closed form in `x = Dk/k`, `Dx`, `y = τ - I`, `Dy`,
  `D²y`, `s`, `K`. The third derivatives of `k` cancel. The computation runs in the
  differential ring `smooth J`, as in `riccati_identity`.

The formula holds for every profile with `b = 0` (both binormal branches, any `h`, `d₃`, `e`,
`j`). -/

@[expose] public section

namespace QS.RankRows

open QS.Pressure QS.RankOne MvPolynomial QS.PressureRowModel QS.RankDisk

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {d : Data} {J : Set ℝ}

/-- The closed form of the curl part of `R₂₀` for `b = 0` under the tilt law, with `x = L₀`, `y = τ - I`. -/
def initialTwoZero (d : Data) (l : ℝ) : ℝ :=
  4 * d.c.I + 6 * d.c.P * d.c.h * (d.τ l - d.c.I) - 2 * d.c.P - 10 * (d.τ l - d.c.I) +
    d.K l * (d.c.a₃ - 3 * d.c.d₃ * d.s l + 3 * d.c.e * d.s l ^ 2 - d.c.j * d.s l ^ 3) +
    (8 * d.c.I ^ 2 * (d.τ l - d.c.I) - 2 * d.c.I * deriv d.L₀ l - 8 * d.c.I * (d.τ l - d.c.I) ^ 2 +
      d.c.e - d.c.j * d.s l - 8 * d.L₀ l ^ 2 * (d.τ l - d.c.I) - 2 * d.L₀ l * deriv d.τ l +
      2 * deriv d.L₀ l * (d.τ l - d.c.I) - 16 * (d.τ l - d.c.I) ^ 3 - deriv (deriv d.τ) l) / d.K l

/-- `R₂₀` is the curl coefficient of `before 2` plus the free change `2K Df₂` (`b = 0`). -/
theorem row_two_zero (hb : d.c.b = 0) (l : ℝ) :
    d.row 2 0 l = 2 * coeff (d.E₂ (d.before 2)) 2 0 l - coeff (d.E₁ (d.before 2)) 1 1 l +
      2 * d.K l * deriv (d.f 2) l := by
  have hsel : d.selectFree 2 (d.before 2) = d.f 2 := by
    funext x
    simp [Data.selectFree, hb]
  have h := change_coeff (d := d) (m := 2) le_rfl (d.f 2) (i := 0) (by norm_num) l
  have e1 : d.row 2 0 l = coeff (d.residual (Data.addFree 2 (d.before 2)
      (d.selectFree 2 (d.before 2))) 2) (2 - 1 - 0) 0 l := rfl
  have e2 : coeff (d.increment 2 (d.f 2)) (2 - 1 - 0) 0 = fun x => 2 * d.K x * deriv (d.f 2) x := by
    simp only [Data.increment, Nat.reduceSub, pow_one, pow_zero, mul_one]
    simp (config := { decide := true }) only [cf_sub, cf_mul_10, cf_axial, cf_u, cf_v,
      ↓reduceIte, true_and, and_true, false_and, and_false, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, zero_sub, sub_zero]
    funext x
    simp [hb, Data.X]
  have e3 : d.initial 2 0 = coeff (du (d.E₂ (d.before 2))) 1 0 -
      coeff (dv (d.E₁ (d.before 2))) 1 0 := by
    simp only [Data.initial, Data.residual, Nat.reduceSub]
    rw [cf_degreePart, if_pos (by norm_num), cf_sub]
  rw [e1, hsel, h, e2, e3, cf_du, cf_dv]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, Pi.one_apply,
    Pi.natCast_apply, Nat.cast_zero, Nat.cast_one]
  ring

section b0

variable (hb : d.c.b = 0)
include hb

theorem cf_E₂B_20 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (d.E₂ (d.before 2)) 2 0 l = -(coeff (n₂ d) 2 0 l * d.τ l) - d.τ l + d.K l * d.c.a₃ / 2 -
      3 / 2 * d.K l * d.c.d₃ * d.s l + 3 / 2 * d.K l * d.c.e * d.s l ^ 2 -
      1 / 2 * d.K l * d.c.j * d.s l ^ 3 - 2 * d.K l * d.c.h - 4 * d.K l * d.c.h * coeff (n₂ d) 2 0 l -
      2 * d.K l * deriv d.s l - 4 * d.K l * deriv d.s l * coeff (n₂ d) 2 0 l -
      (d.K l)⁻¹ * d.L₀ l * coeff (n₂ d) 1 1 l + coeff (w₂ d) 1 1 l - 2 / 3 * d.c.P + 2 * d.c.I := by
  simp only [E₁_eq, E₂_eq, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, Xu_N, Xu_L, Xu_T, Xv_N, Xv_L, Xv_T, before_two_N, before_two_L, before_two_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb, cf_w₂_of_ne, cf_du (w₂ d), cf_dv (w₂ d), cf_n₂_of_ne, cf_du (n₂ d), cf_dv (n₂ d), cf_l₂_of_ne, cf_l₂_20, cf_l₂_11 hb, cf_l₂_02 hb, cf_du (l₂ d), cf_dv (l₂ d), deriv_one_add_two_mul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd, cf_l₂_20, Pi.zero_apply]
  field_simp
  ring

theorem cf_E₁B_11 (l : ℝ) (hK : d.K l ≠ 0) :
    coeff (d.E₁ (d.before 2)) 1 1 l = -(2 * d.τ l * coeff (n₂ d) 2 0 l) - d.K l * d.c.h -
      2 * d.K l * d.c.h * coeff (n₂ d) 2 0 l - d.K l * deriv d.s l -
      2 * d.K l * deriv d.s l * coeff (n₂ d) 2 0 l + (d.K l)⁻¹ * deriv (coeff (n₂ d) 1 1) l -
      (d.K l)⁻¹ * d.c.e + (d.K l)⁻¹ * d.c.j * d.s l + 2 * (d.K l)⁻¹ * d.c.h * coeff (n₂ d) 0 2 l +
      2 * (d.K l)⁻¹ * deriv d.s l * coeff (n₂ d) 0 2 l - 2 * (d.K l)⁻¹ * d.L₀ l * coeff (n₂ d) 1 1 l +
      2 / 3 * d.c.P - 2 * d.c.I := by
  simp only [E₁_eq, E₂_eq, metric_eq, velocity_N, velocity_L, velocity_T, advect_eq, Xu_N, Xu_L, Xu_T, Xv_N, Xv_L, Xv_T, before_two_N, before_two_L, before_two_T, du_add, du_sub, du_mul, du_scalar, du_axial, du_u, du_v, du_neg, dv_add, dv_sub, dv_mul, dv_scalar, dv_axial, dv_u, dv_v, dv_neg, du_one, dv_one, du_zero, dv_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, neg_zero]
  simp (config := { decide := true }) only [cf_add, cf_sub, cf_neg, cf_mul_00, cf_mul_10, cf_mul_01, cf_mul_20, cf_mul_11, cf_mul_02, cf_axial, cf_scalar, cf_one, cf_zero, cf_u, cf_v, cf_natCast, cf_ofNat, cf_pow_two, cf_D, cf_degreePart, deriv_one_fun, deriv_zero_fun, deriv_neg_fun, const_zero_fun, const_one_fun, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, mul_one, one_mul, ↓reduceIte, true_and, and_true, false_and, and_false, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, cf_Hu_00 hb, cf_Hu_10 hb, cf_Hu_01 hb, cf_Hu_20 hb, cf_Hu_11 hb, cf_Hu_02 hb, cf_Hv_00 hb, cf_Hv_10 hb, cf_Hv_01 hb, cf_Hv_20 hb, cf_Hv_11 hb, cf_Hv_02 hb, cf_invF_00, cf_invF_10, cf_invF_01, cf_invF_20, cf_invF_11, cf_invF_02, cf_q_00 hb, cf_q_10 hb, cf_q_01 hb, cf_q_20 hb, cf_q_11 hb, cf_q_02 hb, cf_lambda_00 hb, cf_lambda_10 hb, cf_lambda_01 hb, cf_w₂_of_ne, cf_du (w₂ d), cf_dv (w₂ d), cf_n₂_of_ne, cf_du (n₂ d), cf_dv (n₂ d), cf_l₂_of_ne, cf_l₂_20, cf_l₂_11 hb, cf_l₂_02 hb, cf_du (l₂ d), cf_dv (l₂ d), deriv_one_add_two_mul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, Pi.zero_apply, Pi.natCast_apply, Pi.ofNat_apply, Pi.inv_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd, cf_l₂_20, Pi.zero_apply]
  field_simp
  ring

end b0

/-! ### The closed form in the differential ring -/

section regular

variable (hreg : d.RegularOn J)
include hreg

theorem rep_L : RankDisk.Rep (eL d hreg.isOpen) d.L₀ := fun l => by
  simp only [eL, map_mul, rep_i hreg l, Rep.deriv hreg.isOpen (rep_k hreg) l, Data.L₀]
  rw [div_eq_mul_inv]

/-- The curl part of `R₂₀` in closed form (`b = 0`, tilt law): the third derivatives of `k` cancel. -/
theorem initial_two_zero (hric : d.RiccatiOn J) (hb : d.c.b = 0) (x : J) :
    2 * coeff (d.E₂ (d.before 2)) 2 0 x - coeff (d.E₁ (d.before 2)) 1 1 x = initialTwoZero d x := by
  have hk := (hreg.positive x x.2).ne'
  have hJ := hreg.isOpen
  rw [cf_E₂B_20 hb x (K_ne hreg x), cf_E₁B_11 hb x (K_ne hreg x), initialTwoZero,
    ← Rep.deriv hJ (rep_N11 hreg hb) x, ← rep_N20 hreg hb x, ← rep_N11 hreg hb x,
    ← rep_N02 hreg hb x, ← rep_W11 hreg hb x, ← Rep.deriv hJ (rep_L hreg) x,
    ← Rep.deriv hJ (Rep.deriv hJ (rep_t hreg)) x, ← Rep.deriv hJ (rep_t hreg) x, hric x x.2, hb]
  simp only [eN20, eN11, eN02, eW20, eW11, eW02, eα, eh, eL, map_add, map_sub, map_mul,
    map_neg, map_pow, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    δ_cst, δ_gi hreg, δ_gs hreg hric hb, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add, sub_zero, ev_cst, map_natCast, rep_k hreg x, rep_i hreg x,
    rep_t hreg x, rep_s hreg x, Data.K, Data.L₀, map_ofNat, map_zero, δ_two,
    ← Rep.deriv hJ (rep_k hreg) x]
  field_simp
  ring

/-- **`R₂₀` in closed form** for `b = 0` on an open set of regular data with the tilt law. -/
theorem row_two_zero_closed (hric : d.RiccatiOn J) (hb : d.c.b = 0) (l : ℝ) (hl : l ∈ J) :
    d.row 2 0 l = 2 * d.K l * deriv (d.f 2) l + initialTwoZero d l := by
  have h := initial_two_zero hreg hric hb ⟨l, hl⟩
  simp only at h
  rw [row_two_zero hb l, ← h]
  ring

end regular

end

end QS.RankRows
