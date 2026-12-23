module

public import QS.Lib.RankRowsJet3
public import QS.Lib.RankDiskRecenter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! **The degree-three shape of `RankOneDisk` for `b = 0`.**

`shape 2 = S₂ = (x + n₂, z - ℓ₂ + f₂ x², -w₂)` (the degree-two solves and the free coefficient
`f₂`), and `before 3 = (x + n₂ + n₃, z - ℓ₂ + f₂ x² - ℓ₃, -w₂ - w₃)` with the tangent, normal
and binormal solves `w₃`, `n₃`, `ℓ₃` of `triangular 3`. `row_three_two`:
`R₃₂ = E₂(before 3)₁₂ - 3 E₁(before 3)₀₃` (for `b = 0` the free change of the third column
vanishes). -/

@[expose] public section

namespace QS.RankRows

open QS.Pressure QS.RankOne QS.RankDisk

noncomputable section

set_option linter.unusedSimpArgs false

/-- `shape 2` for `b = 0`. -/
def S₂ (d : Data) : Triple := ⟨u + n₂ d, v - l₂ d + axial (d.f 2) * u ^ 2, 0 - w₂ d⟩

/-- Tangent solve at degree three. -/
def w₃ (d : Data) : Poly :=
  scalar (1 / ((3 : ℕ) : ℝ)) * degreePart (u * d.E₁ (S₂ d) + v * d.E₂ (S₂ d)) 3

def V₃ (d : Data) : Triple := ⟨(S₂ d).N, (S₂ d).L, (S₂ d).T - w₃ d⟩

/-- Normal solve at degree three. -/
def n₃ (d : Data) : Poly := scalar (1 / 2) * degreePart (d.normResidual (V₃ d)) 3

def Z₃ (d : Data) : Triple := ⟨(V₃ d).N + n₃ d, (V₃ d).L, (V₃ d).T⟩

/-- Binormal solve at degree three. -/
def l₃ (d : Data) : Poly := integralV (degreePart (d.areaResidual (Z₃ d)) (3 - 1))

variable {d : Data}
/-- `R₃₁` is the curl coefficient `(1,1)` of `before 3` (`b = 0`: the free change of the third column has no
`uv` term). -/
theorem row_three_one (hb : d.c.b = 0) (l : ℝ) :
    d.row 3 1 l = 2 * coeff (d.E₂ (d.before 3)) 2 1 l - 2 * coeff (d.E₁ (d.before 3)) 1 2 l := by
  have h := change_coeff (d := d) (m := 3) (by norm_num) (d.selectFree 3 (d.before 3)) (i := 1)
    (by norm_num) l
  have e1 : d.row 3 1 l = coeff (d.residual (Data.addFree 3 (d.before 3)
      (d.selectFree 3 (d.before 3))) 3) (3 - 1 - 1) 1 l := rfl
  have e2 : coeff (d.increment 3 (d.selectFree 3 (d.before 3))) (3 - 1 - 1) 1 = 0 := by
    simp only [Data.increment, Nat.reduceSub, pow_one]
    simp (config := { decide := true }) only [cf_sub, cf_mul_20, cf_mul_11, cf_mul_10, cf_mul_01, cf_pow_two,
      cf_mul_00, cf_axial, cf_u, cf_v, ↓reduceIte, true_and, and_true, false_and, and_false, mul_zero,
      zero_mul, add_zero, zero_add, mul_one, one_mul, zero_sub, sub_zero, sub_self]
    funext x
    simp [hb]
  have e3 : d.initial 3 1 = coeff (du (d.E₂ (d.before 3))) 1 1 -
      coeff (dv (d.E₁ (d.before 3))) 1 1 := by
    simp only [Data.initial, Data.residual, Nat.reduceSub]
    rw [cf_degreePart, ite_eq_left (by norm_num), cf_sub]
  rw [e1, h, e2, e3, cf_du, cf_dv]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, Pi.one_apply,
    Pi.natCast_apply, Pi.ofNat_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring


theorem S₂_N (d : Data) : (S₂ d).N = u + n₂ d := rfl
theorem S₂_L (d : Data) : (S₂ d).L = v - l₂ d + axial (d.f 2) * u ^ 2 := rfl
theorem S₂_T (d : Data) : (S₂ d).T = 0 - w₂ d := rfl
theorem V₃_N (d : Data) : (V₃ d).N = u + n₂ d := rfl
theorem V₃_L (d : Data) : (V₃ d).L = v - l₂ d + axial (d.f 2) * u ^ 2 := rfl
theorem V₃_T (d : Data) : (V₃ d).T = 0 - w₂ d - w₃ d := rfl
theorem Z₃_N (d : Data) : (Z₃ d).N = u + n₂ d + n₃ d := rfl
theorem Z₃_L (d : Data) : (Z₃ d).L = v - l₂ d + axial (d.f 2) * u ^ 2 := rfl
theorem Z₃_T (d : Data) : (Z₃ d).T = 0 - w₂ d - w₃ d := rfl

theorem shape_two (hb : d.c.b = 0) : d.shape 2 = S₂ d := by
  have hsel : d.selectFree 2 (d.before 2) = d.f 2 := by
    funext x
    simp [Data.selectFree, hb]
  show Data.addFree 2 (d.before 2) (d.selectFree 2 (d.before 2)) = _
  rw [hsel]
  rfl

theorem before_three (hb : d.c.b = 0) :
    d.before 3 = ⟨u + n₂ d + n₃ d, v - l₂ d + axial (d.f 2) * u ^ 2 - l₃ d, 0 - w₂ d - w₃ d⟩ := by
  show d.triangular 3 (d.shape 2) = _
  rw [shape_two hb]
  rfl

theorem before_three_N (hb : d.c.b = 0) : (d.before 3).N = u + n₂ d + n₃ d := by
  rw [before_three hb]

theorem before_three_L (hb : d.c.b = 0) :
    (d.before 3).L = v - l₂ d + axial (d.f 2) * u ^ 2 - l₃ d := by
  rw [before_three hb]

theorem before_three_T (hb : d.c.b = 0) : (d.before 3).T = 0 - w₂ d - w₃ d := by
  rw [before_three hb]

theorem cf_w₃_of_ne {i j : ℕ} (h : i + j ≠ 3) : coeff (w₃ d) i j = 0 := by
  rw [w₃, cf_scalar_mul, cf_degreePart, if_neg h, mul_zero]

theorem cf_n₃_of_ne {i j : ℕ} (h : i + j ≠ 3) : coeff (n₃ d) i j = 0 := by
  rw [n₃, cf_scalar_mul, cf_degreePart, if_neg h, mul_zero]

theorem cf_l₃_of_ne {i j : ℕ} (h : i + j ≠ 3) : coeff (l₃ d) i j = 0 := by
  rcases j with _ | j
  · exact cf_integralV_zero _ _
  · rw [l₃, cf_integralV_succ, cf_degreePart, if_neg (by omega)]
    funext l
    simp

theorem cf_l₃_30 : coeff (l₃ d) 3 0 = 0 := cf_integralV_zero _ _

theorem cf_l₃_21 : coeff (l₃ d) 2 1 = coeff (d.areaResidual (Z₃ d)) 2 0 := by
  have e : coeff (l₃ d) 2 1 = fun l => coeff (degreePart (d.areaResidual (Z₃ d)) (3 - 1)) 2 0 l /
      (((0 : ℕ) : ℝ) + 1) := cf_integralV_succ _ 2 0
  rw [e, cf_degreePart, if_pos (by norm_num)]
  funext l
  simp

theorem cf_l₃_12 : coeff (l₃ d) 1 2 = fun l => coeff (d.areaResidual (Z₃ d)) 1 1 l / 2 := by
  have e : coeff (l₃ d) 1 2 = fun l => coeff (degreePart (d.areaResidual (Z₃ d)) (3 - 1)) 1 1 l /
      (((1 : ℕ) : ℝ) + 1) := cf_integralV_succ _ 1 1
  rw [e, cf_degreePart, if_pos (by norm_num)]
  funext l
  norm_num

theorem cf_l₃_03 : coeff (l₃ d) 0 3 = fun l => coeff (d.areaResidual (Z₃ d)) 0 2 l / 3 := by
  have e : coeff (l₃ d) 0 3 = fun l => coeff (degreePart (d.areaResidual (Z₃ d)) (3 - 1)) 0 2 l /
      (((2 : ℕ) : ℝ) + 1) := cf_integralV_succ _ 0 2
  rw [e, cf_degreePart, if_pos (by norm_num)]
  funext l
  norm_num

/-- `R₃₂` is the curl coefficient of `before 3` (`b = 0`: the free change of the third column vanishes). -/
theorem row_three_two (hb : d.c.b = 0) (l : ℝ) :
    d.row 3 2 l = coeff (d.E₂ (d.before 3)) 1 2 l - 3 * coeff (d.E₁ (d.before 3)) 0 3 l := by
  have h := change_coeff (d := d) (m := 3) (by norm_num) (d.selectFree 3 (d.before 3)) (i := 2)
    (by norm_num) l
  have e1 : d.row 3 2 l = coeff (d.residual (Data.addFree 3 (d.before 3)
      (d.selectFree 3 (d.before 3))) 3) (3 - 1 - 2) 2 l := rfl
  have e2 : coeff (d.increment 3 (d.selectFree 3 (d.before 3))) (3 - 1 - 2) 2 = 0 := by
    simp only [Data.increment, Nat.reduceSub, pow_one]
    simp (config := { decide := true }) only [cf_sub, cf_mul_02, cf_mul_01, cf_pow_two, cf_mul_00,
      cf_mul_10, cf_axial, cf_u, cf_v, ↓reduceIte, true_and, and_true, false_and, and_false, mul_zero,
      zero_mul, add_zero, zero_add, mul_one, one_mul, zero_sub, sub_zero, sub_self]
  have e3 : d.initial 3 2 = coeff (du (d.E₂ (d.before 3))) 0 2 -
      coeff (dv (d.E₁ (d.before 3))) 0 2 := by
    simp only [Data.initial, Data.residual, Nat.reduceSub]
    rw [cf_degreePart, if_pos (by norm_num), cf_sub]
  rw [e1, h, e2, e3, cf_du, cf_dv]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, Pi.one_apply,
    Pi.natCast_apply, Pi.ofNat_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

end

end QS.RankRows
