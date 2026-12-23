module

public import QS.Proofs.DiskRowsDirect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The six oscillator slots through degree four. Evaluate the angular derivative
by the two Cartesian coefficient shifts. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

theorem cf_u_mul (P : Poly) (i j : ℕ) :
    coeff (u * P) i j = if i = 0 then 0 else coeff P (i-1) j := by
  cases i with
  | zero => rw [cf_u_mul_zero, ite_eq_left rfl]
  | succ i => rw [cf_u_mul_succ, ite_eq_right (by omega)]; rfl

theorem cf_v_mul (P : Poly) (i j : ℕ) :
    coeff (v * P) i j = if j = 0 then 0 else coeff P i (j-1) := by
  cases j with
  | zero => rw [cf_v_mul_zero, ite_eq_left rfl]
  | succ j => rw [cf_v_mul_succ, ite_eq_right (by omega)]; rfl

theorem cf_q_mul (P : Poly) (i j : ℕ) :
    coeff (q * P) i j = (if i < 2 then 0 else coeff P (i-2) j) +
      (if j < 2 then 0 else coeff P i (j-2)) := by
  rw [q, sq, sq, add_mul, mul_assoc, mul_assoc, cf_add, cf_u_mul, cf_v_mul,
    cf_u_mul, cf_v_mul, Nat.sub_sub, Nat.sub_sub]
  split_ifs <;> first | rfl | omega

theorem cf_rot (P : Poly) (i j : ℕ) : coeff (R P) i j =
    (if i = 0 then 0 else ((j : ℝ → ℝ) + 1) * coeff P (i-1) (j+1)) -
    (if j = 0 then 0 else ((i : ℝ → ℝ) + 1) * coeff P (i+1) (j-1)) := by
  rw [R, cf_sub, cf_u_mul, cf_v_mul, cf_dv, cf_du]

theorem slots1 : Finset.Icc 1 (1 : ℕ) = {1} := by decide
theorem slots2 : Finset.Icc 1 (2 : ℕ) = {1,2} := by decide
theorem slots3 : Finset.Icc 1 (3 : ℕ) = {1,2,3} := by decide
theorem slots4 : Finset.Icc 1 (4 : ℕ) = {1,2,3,4} := by decide

variable (d : PressureData)

theorem rho2 :
    rho d 2 0 = d.modes.b 1 1 ∧
    rho d 2 1 = -d.modes.a 1 1 := by
  norm_num [rho, transported, slots1, Finset.sum_insert, cf_rot, harmonic, cf_q_mul, cf_add,
    cf_sub, cf_u_mul, cf_v_mul, cf_u, cf_v, cf_axial_mul]

theorem rho3 :
    rho d 3 0 = 2*d.modes.b 2 2 ∧
    rho d 3 1 = -4*d.modes.a 2 2 ∧
    rho d 3 2 = -2*d.modes.b 2 2 := by
  norm_num [rho, transported, slots2, Finset.sum_insert, cf_rot, harmonic, cf_q_mul, cf_add,
    cf_sub, cf_u_mul, cf_v_mul, cf_u, cf_v, cf_axial_mul]
  (repeat' apply And.intro) <;> ring

theorem rho4 :
    rho d 4 0 = d.modes.b 3 1 + 3*d.modes.b 3 3 ∧
    rho d 4 1 = -d.modes.a 3 1 - 9*d.modes.a 3 3 ∧
    rho d 4 2 = d.modes.b 3 1 - 9*d.modes.b 3 3 ∧
    rho d 4 3 = -d.modes.a 3 1 + 3*d.modes.a 3 3 := by
  norm_num [rho, transported, slots3, Finset.sum_insert, cf_rot, harmonic, cf_q_mul, cf_add,
    cf_sub, cf_u_mul, cf_v_mul, cf_u, cf_v, cf_axial_mul]
  (repeat' apply And.intro) <;> ring

theorem rho5 :
    rho d 5 0 = 2*d.modes.b 4 2 + 4*d.modes.b 4 4 ∧
    rho d 5 1 = -4*d.modes.a 4 2 - 16*d.modes.a 4 4 ∧
    rho d 5 2 = -24*d.modes.b 4 4 ∧
    rho d 5 3 = -4*d.modes.a 4 2 + 16*d.modes.a 4 4 ∧
    rho d 5 4 = -2*d.modes.b 4 2 + 4*d.modes.b 4 4 := by
  norm_num [rho, transported, slots4, Finset.sum_insert, cf_rot, harmonic, cf_q_mul, cf_add,
    cf_sub, cf_u_mul, cf_v_mul, cf_u, cf_v, cf_axial_mul]
  (repeat' apply And.intro) <;> ring

end

end QS.DiskRows
