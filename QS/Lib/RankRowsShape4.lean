module

public import QS.Lib.RankRowsShape3
public import QS.Lib.RankRowsJet4
import Mathlib.Tactic.Ring

/-! **The shape through degree four** of the recursion of `RankOneDisk` for `b = 0`:
`shape 3 = S₃` (with the free `f₃ u³`), the degree-four solves `w₄, n₄, ℓ₄` (`ℓ₄` through the
area residual of `Z₄`), `before 4`, and the rows `R₃₀` (`row_three_zero`, with the free change
`3K Df₃`), `R₄₂`, `R₄₃` (`row_four_two`, `row_four_three`) as curl coefficients. Valid for any
rank-one data with `b = 0`. -/

@[expose] public section

namespace QS.RankRows

open QS.Pressure QS.RankOne QS.RankDisk

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- `shape 3` for `b = 0`. -/
def S₃ (d : Data) : Triple :=
  ⟨u + n₂ d + n₃ d, v - l₂ d + axial (d.f 2) * u ^ 2 - l₃ d + axial (d.f 3) * u ^ 3, 0 - w₂ d - w₃ d⟩

/-- Tangent solve at degree four. -/
def w₄ (d : Data) : Poly :=
  scalar (1 / ((4 : ℕ) : ℝ)) * degreePart (u * d.E₁ (S₃ d) + v * d.E₂ (S₃ d)) 4

def V₄ (d : Data) : Triple := ⟨(S₃ d).N, (S₃ d).L, (S₃ d).T - w₄ d⟩

/-- Normal solve at degree four. -/
def n₄ (d : Data) : Poly := scalar (1 / 2) * degreePart (d.normResidual (V₄ d)) 4

def Z₄ (d : Data) : Triple := ⟨(V₄ d).N + n₄ d, (V₄ d).L, (V₄ d).T⟩

/-- Binormal solve at degree four. -/
def l₄ (d : Data) : Poly := integralV (degreePart (d.areaResidual (Z₄ d)) (4 - 1))

variable {d : Data}

theorem S₃_N (d : Data) : (S₃ d).N = u + n₂ d + n₃ d := rfl
theorem S₃_L (d : Data) :
    (S₃ d).L = v - l₂ d + axial (d.f 2) * u ^ 2 - l₃ d + axial (d.f 3) * u ^ 3 := rfl
theorem S₃_T (d : Data) : (S₃ d).T = 0 - w₂ d - w₃ d := rfl
theorem V₄_N (d : Data) : (V₄ d).N = u + n₂ d + n₃ d := rfl
theorem V₄_L (d : Data) :
    (V₄ d).L = v - l₂ d + axial (d.f 2) * u ^ 2 - l₃ d + axial (d.f 3) * u ^ 3 := rfl
theorem V₄_T (d : Data) : (V₄ d).T = 0 - w₂ d - w₃ d - w₄ d := rfl
theorem Z₄_N (d : Data) : (Z₄ d).N = u + n₂ d + n₃ d + n₄ d := rfl
theorem Z₄_L (d : Data) :
    (Z₄ d).L = v - l₂ d + axial (d.f 2) * u ^ 2 - l₃ d + axial (d.f 3) * u ^ 3 := rfl
theorem Z₄_T (d : Data) : (Z₄ d).T = 0 - w₂ d - w₃ d - w₄ d := rfl

theorem shape_three (hb : d.c.b = 0) : d.shape 3 = S₃ d := by
  have hsel : d.selectFree 3 (d.before 3) = d.f 3 := by
    funext x
    simp [Data.selectFree, hb]
  show Data.addFree 3 (d.before 3) (d.selectFree 3 (d.before 3)) = _
  rw [hsel, before_three hb]
  rfl

theorem before_four (hb : d.c.b = 0) :
    d.before 4 = ⟨u + n₂ d + n₃ d + n₄ d,
      v - l₂ d + axial (d.f 2) * u ^ 2 - l₃ d + axial (d.f 3) * u ^ 3 - l₄ d,
      0 - w₂ d - w₃ d - w₄ d⟩ := by
  show d.triangular 4 (d.shape 3) = _
  rw [shape_three hb]
  rfl

theorem before_four_N (hb : d.c.b = 0) : (d.before 4).N = u + n₂ d + n₃ d + n₄ d := by
  rw [before_four hb]

theorem before_four_L (hb : d.c.b = 0) :
    (d.before 4).L = v - l₂ d + axial (d.f 2) * u ^ 2 - l₃ d + axial (d.f 3) * u ^ 3 - l₄ d := by
  rw [before_four hb]

theorem before_four_T (hb : d.c.b = 0) : (d.before 4).T = 0 - w₂ d - w₃ d - w₄ d := by
  rw [before_four hb]

theorem cf_w₄_of_ne {i j : ℕ} (h : i + j ≠ 4) : coeff (w₄ d) i j = 0 := by
  rw [w₄, cf_scalar_mul, cf_degreePart, if_neg h, mul_zero]

theorem cf_n₄_of_ne {i j : ℕ} (h : i + j ≠ 4) : coeff (n₄ d) i j = 0 := by
  rw [n₄, cf_scalar_mul, cf_degreePart, if_neg h, mul_zero]

theorem cf_l₄_of_ne {i j : ℕ} (h : i + j ≠ 4) : coeff (l₄ d) i j = 0 := by
  rcases j with _ | j
  · exact cf_integralV_zero _ _
  · rw [l₄, cf_integralV_succ, cf_degreePart, if_neg (by omega)]
    funext l
    simp

theorem cf_l₄_40 : coeff (l₄ d) 4 0 = 0 := cf_integralV_zero _ _

theorem cf_l₄_22 : coeff (l₄ d) 2 2 = fun l => coeff (d.areaResidual (Z₄ d)) 2 1 l / 2 := by
  have e : coeff (l₄ d) 2 2 = fun l => coeff (degreePart (d.areaResidual (Z₄ d)) (4 - 1)) 2 1 l /
      (((1 : ℕ) : ℝ) + 1) := cf_integralV_succ _ 2 1
  rw [e, cf_degreePart, if_pos (by norm_num)]
  funext l
  norm_num

theorem cf_l₄_13 : coeff (l₄ d) 1 3 = fun l => coeff (d.areaResidual (Z₄ d)) 1 2 l / 3 := by
  have e : coeff (l₄ d) 1 3 = fun l => coeff (degreePart (d.areaResidual (Z₄ d)) (4 - 1)) 1 2 l /
      (((2 : ℕ) : ℝ) + 1) := cf_integralV_succ _ 1 2
  rw [e, cf_degreePart, if_pos (by norm_num)]
  funext l
  norm_num

theorem cf_l₄_04 : coeff (l₄ d) 0 4 = fun l => coeff (d.areaResidual (Z₄ d)) 0 3 l / 4 := by
  have e : coeff (l₄ d) 0 4 = fun l => coeff (degreePart (d.areaResidual (Z₄ d)) (4 - 1)) 0 3 l /
      (((3 : ℕ) : ℝ) + 1) := cf_integralV_succ _ 0 3
  rw [e, cf_degreePart, if_pos (by norm_num)]
  funext l
  norm_num

/-- `R₃₀` for `b = 0`: two curl coefficients of `before 3` and the free change `3K Df₃`. -/
theorem row_three_zero (hb : d.c.b = 0) (l : ℝ) :
    d.row 3 0 l = 3 * coeff (d.E₂ (d.before 3)) 3 0 l - coeff (d.E₁ (d.before 3)) 2 1 l +
      3 * d.K l * deriv (d.f 3) l := by
  have hsel : d.selectFree 3 (d.before 3) = d.f 3 := by
    funext x
    simp [Data.selectFree, hb]
  have h := change_coeff (d := d) (m := 3) (by norm_num) (d.f 3) (i := 0) (by norm_num) l
  have e1 : d.row 3 0 l = coeff (d.residual (Data.addFree 3 (d.before 3)
      (d.selectFree 3 (d.before 3))) 3) (3 - 1 - 0) 0 l := rfl
  have e2 : coeff (d.increment 3 (d.f 3)) (3 - 1 - 0) 0 = fun x => 3 * d.K x * deriv (d.f 3) x := by
    simp only [Data.increment, Nat.reduceSub, pow_one]
    simp (config := { decide := true }) only [cf_sub, cf_mul_20, cf_mul_11, cf_mul_10, cf_mul_01,
      cf_mul_02, cf_pow_two, cf_mul_00, cf_axial, cf_u, cf_v, ↓reduceIte, true_and, and_true, false_and,
      and_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, zero_sub, sub_zero]
    funext x
    simp [hb, Data.X]
  have e3 : d.initial 3 0 = coeff (du (d.E₂ (d.before 3))) 2 0 -
      coeff (dv (d.E₁ (d.before 3))) 2 0 := by
    simp only [Data.initial, Data.residual, Nat.reduceSub]
    rw [cf_degreePart, if_pos (by norm_num), cf_sub]
  rw [e1, hsel, h, e2, e3, cf_du, cf_dv]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, Pi.one_apply,
    Pi.natCast_apply, Pi.ofNat_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- `R₄₂` is a curl coefficient of `before 4` (any `b`: the free change has no `uv²` term). -/
theorem row_four_two (l : ℝ) :
    d.row 4 2 l = 2 * coeff (d.E₂ (d.before 4)) 2 2 l - 3 * coeff (d.E₁ (d.before 4)) 1 3 l := by
  have h := change_coeff (d := d) (m := 4) (by norm_num) (d.selectFree 4 (d.before 4)) (i := 2)
    (by norm_num) l
  have e1 : d.row 4 2 l = coeff (d.residual (Data.addFree 4 (d.before 4)
      (d.selectFree 4 (d.before 4))) 4) (4 - 1 - 2) 2 l := rfl
  have e2 : coeff (d.increment 4 (d.selectFree 4 (d.before 4))) (4 - 1 - 2) 2 = 0 := by
    simp only [Data.increment, Nat.reduceSub]
    simp (config := { decide := true }) only [cf_sub, cf_mul_12, cf_mul_02, cf_mul_11, cf_mul_01,
      cf_mul_10, cf_mul_00, cf_mul_20, cf_pow_two, cf_pow_three, cf_axial, cf_u, cf_v, ↓reduceIte,
      true_and, and_true, false_and, and_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      zero_sub, sub_zero, sub_self]
  have e3 : d.initial 4 2 = coeff (du (d.E₂ (d.before 4))) 1 2 -
      coeff (dv (d.E₁ (d.before 4))) 1 2 := by
    simp only [Data.initial, Data.residual, Nat.reduceSub]
    rw [cf_degreePart, if_pos (by norm_num), cf_sub]
  rw [e1, h, e2, e3, cf_du, cf_dv]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, Pi.one_apply,
    Pi.natCast_apply, Pi.ofNat_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- `R₄₃` is a curl coefficient of `before 4` (any `b`: the free change has no `v³` term). -/
theorem row_four_three (l : ℝ) :
    d.row 4 3 l = coeff (d.E₂ (d.before 4)) 1 3 l - 4 * coeff (d.E₁ (d.before 4)) 0 4 l := by
  have h := change_coeff (d := d) (m := 4) (by norm_num) (d.selectFree 4 (d.before 4)) (i := 3)
    (by norm_num) l
  have e1 : d.row 4 3 l = coeff (d.residual (Data.addFree 4 (d.before 4)
      (d.selectFree 4 (d.before 4))) 4) (4 - 1 - 3) 3 l := rfl
  have e2 : coeff (d.increment 4 (d.selectFree 4 (d.before 4))) (4 - 1 - 3) 3 = 0 := by
    simp only [Data.increment, Nat.reduceSub]
    simp (config := { decide := true }) only [cf_sub, cf_mul_03, cf_mul_02, cf_mul_01, cf_mul_00,
      cf_mul_11, cf_mul_10, cf_mul_20, cf_mul_12, cf_mul_21, cf_mul_30, cf_pow_two, cf_pow_three,
      cf_axial, cf_u, cf_v, ↓reduceIte, true_and, and_true, false_and, and_false, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, one_mul, zero_sub, sub_zero, sub_self]
  have e3 : d.initial 4 3 = coeff (du (d.E₂ (d.before 4))) 0 3 -
      coeff (dv (d.E₁ (d.before 4))) 0 3 := by
    simp only [Data.initial, Data.residual, Nat.reduceSub]
    rw [cf_degreePart, if_pos (by norm_num), cf_sub]
  rw [e1, h, e2, e3, cf_du, cf_dv]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, Pi.one_apply,
    Pi.natCast_apply, Pi.ofNat_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

end

end QS.RankRows
