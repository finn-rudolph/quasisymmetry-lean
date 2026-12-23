module

public import QS.Proofs.DiskRowsFree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Deleting the newest pairs preserves the whole earlier reconstruction. The direct
change is the angular derivative of their homogeneous polynomial divided by m+1. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable (d : PressureData) {j m : ℕ}

theorem transported_without (c : TransportPairs) (j r : ℕ) :
    transported (c.without j) r = if r = j then 0 else transported c r := by
  by_cases h : r = j
  · subst r
    simp [transported, TransportPairs.without, axial]
  · simp [transported, TransportPairs.without, h]

theorem radial_diff (hj : 1 ≤ j) (h4 : j ≤ 4) :
    radial d - radial (d.without j) = transported d.modes j := by
  simp only [radial, PressureData.without, transported_without, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [hr]
  · exact fun h => False.elim (h (Finset.mem_Icc.mpr ⟨hj,h4⟩))

theorem Pu_diff (X : Triple) (hj : 1 ≤ j) (h4 : j ≤ 4) :
    Pu d X - Pu (d.without j) X = -u * (density d.profiles * transported d.modes j) := by
  rw [← radial_diff d hj h4, Pu, Pu]
  change _ - (dot (W d X) (Xu X) - density d.profiles * (u * radial (d.without j) -
    v * angular d.profiles)) = _
  ring

theorem Pv_diff (X : Triple) (hj : 1 ≤ j) (h4 : j ≤ 4) :
    Pv d X - Pv (d.without j) X = -v * (density d.profiles * transported d.modes j) := by
  rw [← radial_diff d hj h4, Pv, Pv]
  change _ - (dot (W d X) (Xv X) - density d.profiles * (v * radial (d.without j) +
    u * angular d.profiles)) = _
  ring

theorem euler_same (X : Triple) (hj : 1 ≤ j) (h4 : j ≤ 4) (hm : m ≤ j + 1) :
    degreePart (Pressure.euler d X) m = degreePart (Pressure.euler (d.without j) X) m := by
  apply degreePart_eq_of_highOrder
  have e : Pressure.euler d X - Pressure.euler (d.without j) X =
      -q * (density d.profiles * transported d.modes j) := by
    rw [Pressure.euler, Pressure.euler, add_sub_add_comm, ← mul_sub, ← mul_sub, Pu_diff d X hj h4,
      Pv_diff d X hj h4, q]
    ring
  rw [e]; exact q_order.neg.mul_of_le ((transported_order _ _).mul_left _) (by omega)

theorem before_same (X : Triple) (hj : 1 ≤ j) (h4 : j ≤ 4) (hm : m ≤ j + 1) :
    beforeFree d m X = beforeFree (d.without j) m X := by
  unfold beforeFree
  rw [euler_same d X hj h4 hm]; rfl

theorem curl_diff (X : Triple) (hj : 1 ≤ j) (h4 : j ≤ 4) :
    (du (Pv d X) - dv (Pu d X)) - (du (Pv (d.without j) X) - dv (Pu (d.without j) X)) =
      R (density d.profiles * transported d.modes j) := by
  rw [sub_sub_sub_comm, ← du_sub, ← dv_sub, Pu_diff d X hj h4, Pv_diff d X hj h4, R,
    du_mul, dv_mul, du_neg, dv_neg, du_v, dv_u]
  ring

theorem column_same (X : Triple) (hj : 1 ≤ j) (h4 : j ≤ 4) (hm : m ≤ j) (hm2 : 2 ≤ m) :
    column d X m 1 = column (d.without j) X m 1 := by
  rw [cf_column d X (by omega), cf_column _ X (by omega)]
  have ho : HighOrder j ((du (Pv d X) - dv (Pu d X)) -
      (du (Pv (d.without j) X) - dv (Pu (d.without j) X))) := by
    rw [curl_diff d X hj h4]
    exact rot_order ((transported_order _ _).mul_left _)
  rw [cf_eq_of_highOrder ho (by omega)]

theorem shape_same (hj : 1 ≤ j) (h4 : j ≤ 4) (i : ℕ) (hi : i + 1 ≤ j) :
    shape d (i+1) = shape (d.without j) (i+1) := by
  induction i with
  | zero => rw [shape, shape]; rfl
  | succ i ih =>
    rw [shape, shape, ih (by omega)]
    unfold advance
    rw [before_same d _ hj h4 (by omega)]
    have hf : ∀ X, free d (i+2) X = free (d.without j) (i+2) X := by
      intro X; funext l
      rw [free, free, column_same d (m := i+2) X hj h4 hi (by omega)]
      rfl
    simp only [hf]

theorem pre_same (hm : 2 ≤ m) (h5 : m ≤ 5) : pre d m = pre (d.without (m-1)) m := by
  have h := shape_same d (j := m-1) (by omega) (by omega) (m-2) (by omega)
  rw [show m-2+1=m-1 by omega] at h
  rw [pre, pre, h, before_same d (j := m-1) _ (by omega) (by omega) (by omega)]

def rho (d : PressureData) (m i : ℕ) :=
  coeff (R (transported d.modes (m-1))) (m-1-i) i

theorem direct (hm : 2 ≤ m) (h5 : m ≤ 5) {i : ℕ} (hi : i < m) (l : ℝ) :
    column d (pre d m) m i l - column (d.without (m-1)) (pre (d.without (m-1)) m) m i l =
      rho d m i l / ((m:ℝ)+1) := by
  have h : HighOrder m (R (density d.profiles * transported d.modes (m-1)) -
      R (transported d.modes (m-1))) := by
    rw [← rot_sub, ← sub_one_mul]
    exact rot_order ((density_order _).mul_of_le (transported_order _ _) (by omega))
  rw [pre_same d hm h5, cf_column d _ hi, cf_column _ _ hi, ← Pi.sub_apply, ← mul_sub,
    ← cf_sub, curl_diff d _ (by omega) (by omega), cf_eq_of_highOrder h (by omega), rho]
  simp only [Pi.mul_apply]; ring

theorem direct_terminal (hm : 2 ≤ m) (h5 : m ≤ 5) {i : ℕ} (hi : i < m) (l : ℝ) :
    coeff (initialTerminal d m - initialTerminal (d.without (m - 1)) m) (m-1-i) i l =
      coeff (R (transported d.modes (m-1))) (m-1-i) i l / ((m:ℝ)+1) := by
  rw [cf_sub, Pi.sub_apply]
  exact direct d hm h5 hi l

end

end QS.DiskRows
