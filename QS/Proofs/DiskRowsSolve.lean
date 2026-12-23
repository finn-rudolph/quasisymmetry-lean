module

public import QS.Proofs.DiskRowsArea
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Inversion of the first three homogeneous pivots. As in RankDiskReconstructInduction,
we compare with any fixed polynomial satisfying the required Taylor equations. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

structure Equations (d : PressureData) (X : Triple) : Prop where
  pu : HighOrder 6 (Pu d X)
  pv : HighOrder 6 (Pv d X)
  long : HighOrder 6 (longResidual d X)
  jac : HighOrder 5 (jacResidual d X)

theorem part_axial_mul (f : ℝ → ℝ) (P : Poly) (m : ℕ) :
    degreePart (axial f * P) m = axial f * degreePart P m := by
  refine poly_ext fun i j => ?_
  rw [cf_degreePart,cf_axial_mul,cf_axial_mul,cf_degreePart]
  split_ifs <;> simp

theorem int_axial_mul (f : ℝ → ℝ) (P : Poly) :
    integralV (axial f * P) = axial f * integralV P := by
  refine poly_ext fun i j => ?_
  rw [cf_axial_mul]
  cases j with
  | zero => rw [cf_integralV_zero,cf_integralV_zero,mul_zero]
  | succ j =>
    rw [cf_integralV_succ,cf_integralV_succ,cf_axial_mul]
    funext l; simp only [Pi.mul_apply]; ring

theorem inv_axial (k : ℝ → ℝ) (hk : ∀ l, 0 < k l) :
    axial k * axial (fun l => (k l)⁻¹) = 1 := by
  rw [axial,axial,← map_mul,← map_one (MvPolynomial.C : (ℝ → ℝ) →+* Poly)]
  congr 1; funext l; exact mul_inv_cancel₀ (hk l).ne'

variable {d : PressureData} {m : ℕ} {X Y : Triple}

theorem Equations.col (e : Equations d Y) (h5 : m ≤ 5) {i : ℕ} (hi : i < m) :
    column d Y m i = 0 := by
  have hc := (highOrder_du e.pv).sub (highOrder_dv e.pu)
  have hz : coeff (du (Pv d Y) - dv (Pu d Y)) (m-1-i) i = 0 :=
    hc _ (by rw [degree_single_add_single]; omega)
  rw [cf_column d _ hi,hz,mul_zero]

theorem solve_T (e : Equations d Y) (hm : 1 ≤ m) (h5 : m ≤ 5)
    (h0 : Close 1 origin X) (h : Close m X Y) :
    HighOrder (m+1) (Y.T - (X.T - scalar (1/(m:ℝ)) * degreePart (Pressure.euler d X) m)) := by
  have hp : HighOrder 7 (Pressure.euler d Y) :=
    (highOrder_u.mul e.pu).add (highOrder_v.mul e.pv)
  have h1 := degreePart_zero_of_highOrder (euler_step d hm h0 h)
  rw [degreePart_sub, degreePart_sub, degreePart_zero_of_highOrder (hp.of_le (by omega)),
    degreePart_euler] at h1
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h2 := scalar_inv_mul_cancel hm0 (degreePart (Y.T-X.T) m)
  convert highOrder_sub_degreePart h.T using 1
  linear_combination -scalar (1/(m:ℝ)) * h1 - h2

theorem solve_N (e : Equations d Y) (hk : ∀ l, 0 < d.k l) (hm : 1 ≤ m) (h5 : m ≤ 5)
    (h0 : Close 1 origin X) (h : Close m X Y) (ht : HighOrder (m+1) (Y.T-X.T)) :
    HighOrder (m+1) (Y.N - (X.N + axial (fun l => 1/(2*d.k l)) *
      degreePart (longResidual d X) m)) := by
  have h1 := degreePart_zero_of_highOrder (long_step d hm h0 h ht)
  have h2 : (2:Poly) * axial d.k = axial (fun l => 2 * d.k l) := by
    rw [← scalar_two,scalar,axial,axial,axial,← map_mul]; rfl
  rw [degreePart_add,degreePart_sub,degreePart_zero_of_highOrder (e.long.of_le (by omega)),
    h2,part_axial_mul] at h1
  have h3 : axial (fun l => 1/(2*d.k l)) * axial (fun l => 2*d.k l) = 1 := by
    rw [mul_comm]; simp only [one_div]
    exact inv_axial _ fun l => mul_pos (by norm_num) (hk l)
  convert highOrder_sub_degreePart h.N using 1
  linear_combination axial (fun l => 1/(2*d.k l)) * h1 - degreePart (Y.N-X.N) m * h3

theorem solve_L (e : Equations d Y) (hk : ∀ l, 0 < d.k l) (hm : 2 ≤ m) (h5 : m ≤ 5)
    (hx : Close 2 (leading d) X) (h : Close m X Y) (hn : HighOrder (m+1) (Y.N-X.N))
    (ht : HighOrder (m+1) (Y.T-X.T)) (hz : coeff X.L m 0 = 0) :
    HighOrder (m+1) (Y.L - (X.L - axial d.k *
      integralV (degreePart (jacResidual d X) (m-1)) + axial (coeff Y.L m 0) * u^m)) := by
  have h1 := degreePart_zero_of_highOrder (m := m-1) ((area_step hm hx h hn ht).of_le (by omega))
  rw [degreePart_sub,degreePart_sub,degreePart_zero_of_highOrder (e.jac.of_le (by omega)),
    part_axial_mul, degreePart_dv _ (by omega)] at h1
  have h2 : degreePart (jacResidual d X) (m-1) =
      -(axial (fun l => (d.k l)⁻¹) * dv (degreePart (Y.L-X.L) m)) := by
    linear_combination -h1
  have h3 := degreePart_sub_integralV (m := m) (by omega) (Y.L-X.L)
  rw [cf_sub,hz,sub_zero] at h3
  have cancel := inv_axial _ hk
  rw [h2,integralV_neg,int_axial_mul,← h3]
  convert highOrder_sub_degreePart h.L using 1
  linear_combination -integralV (dv (degreePart (Y.L-X.L) m)) * cancel

end

end QS.DiskRows
