module

public import QS.Statements.PressureRows
public import QS.Lib.RankDiskReconstructInduction
public import QS.Lib.RankDiskJet
public import QS.Lib.RankDiskSources
public import QS.Lib.RankDiskReconstructJet
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Order estimates for the Cartesian pressure disk. We use the binary polynomial calculus
of RankDisk, including Close and HighOrder, independently of its rank-one recurrence. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

theorem cf_axial_mul (f : ℝ → ℝ) (P : Poly) (i j : ℕ) :
    coeff (axial f * P) i j = f * coeff P i j := MvPolynomial.coeff_C_mul _ _ _

theorem cf_through (P : Poly) (n i j : ℕ) :
    coeff (through P n) i j = if i + j ≤ n then coeff P i j else 0 := by
  classical
  simp only [coeff, through, MvPolynomial.coeff_sum, degreePart,
    MvPolynomial.coeff_homogeneousComponent, degree_single_add_single]
  simp [Finset.sum_ite_eq]

theorem through_sub (P : Poly) (n : ℕ) : HighOrder (n + 1) (through P n - P) :=
  highOrder_of_cf fun i j hij => by
    rw [cf_sub, cf_through, ite_eq_left (by omega), sub_self]

theorem q_order : HighOrder 2 q := (highOrder_u.pow 2).add (highOrder_v.pow 2)

theorem speed_order (r : PressureProfiles) :
    HighOrder 2 (speed r - scalar r.n) := by
  rw [speed, add_assoc, add_sub_cancel_left]
  exact (q_order.mul_left _).add (((q_order.pow 2).of_le (by decide)).mul_left _)

theorem strength_order (r : PressureProfiles) :
    HighOrder 2 (strength r - (1 + u)) := by
  rw [strength, add_sub_cancel_left]
  apply HighOrder.sum
  intro m hm
  apply HighOrder.sum
  intro j _
  have := (Finset.mem_Icc.mp hm).1
  exact ((highOrder_u_pow (m - j)).mul_left _).mul_of_le (highOrder_v.pow j) (by omega)

theorem inv_order (r : PressureProfiles) : HighOrder 1 (invStrengthSq r - 1) := by
  have h : HighOrder 1 (strength r - 1) := by
    have e : strength r - 1 = (strength r - (1 + u)) + u := by ring
    rw [e]; exact ((strength_order r).of_le (by decide)).add highOrder_u
  rw [invStrengthSq]
  refine (show ∀ P : Poly, HighOrder 1 (P - 1) → HighOrder 1 (through P 5 - 1) from
    fun P hP => by simpa using ((through_sub P 5).of_le (by decide : 1 ≤ 6)).add hP) _ ?_
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.cast_zero, zero_add, mul_one, scalar_one, add_sub_cancel_right]
  exact HighOrder.sum _ fun i _ => ((h.pow (i+1)).of_le (by omega)).mul_left _

theorem density_order (r : PressureProfiles) : HighOrder 1 (density r - 1) := by
  have hc : HighOrder 1 (combined r - 1) := by
    unfold combined
    dsimp only
    rw [add_sub_right_comm, add_sub_right_comm, sub_right_comm 1, sub_self, zero_sub]
    exact ((((q_order.of_le (by decide)).mul_left _).neg.add
      (((q_order.pow 2).of_le (by decide)).mul_left _))).add
        (((q_order.pow 3).of_le (by decide)).mul_left _)
  have h := (through_sub (invStrengthSq r * combined r) 5).of_le (by decide : 1 ≤ 6)
  have e : density r - 1 = (through (invStrengthSq r * combined r) 5 -
      invStrengthSq r * combined r) + (invStrengthSq r - 1) * combined r + (combined r - 1) := by
    rw [density]; ring
  rw [e]; exact (h.add ((inv_order r).mul_right _)).add hc

theorem rot_order {m : ℕ} {P : Poly} (hp : HighOrder m P) : HighOrder m (R P) := by
  cases m with
  | zero => exact HighOrder.zero_left _
  | succ n =>
    rw [R, Nat.add_comm]
    exact (highOrder_u.mul (highOrder_dv hp)).sub (highOrder_v.mul (highOrder_du hp))

theorem rot_sub (P Q : Poly) : R (P - Q) = R P - R Q := by
  simp only [R, du_sub, dv_sub]; ring

theorem harmonic_order (j : ℕ) :
    HighOrder j (harmonic j).1 ∧ HighOrder j (harmonic j).2 := by
  induction j with
  | zero => exact ⟨HighOrder.zero_left _, HighOrder.zero_left _⟩
  | succ j ih =>
    rw [harmonic]
    exact ⟨(highOrder_u.mul_of_le ih.1 (by omega)).sub (highOrder_v.mul_of_le ih.2 (by omega)),
      (highOrder_v.mul_of_le ih.1 (by omega)).add (highOrder_u.mul_of_le ih.2 (by omega))⟩

theorem transported_order (c : TransportPairs) (j : ℕ) : HighOrder j (transported c j) := by
  apply HighOrder.sum
  intro m hm
  split_ifs with h
  · have := (Finset.mem_Icc.mp hm).2
    exact (q_order.pow _).mul_of_le
      (((harmonic_order m).1.mul_left _).add ((harmonic_order m).2.mul_left _)) (by omega)
  · exact HighOrder.zero _

def pre (d : PressureData) (m : ℕ) : Triple := beforeFree d m (shape d (m - 1))

def trial (X : Triple) (m : ℕ) (f : ℝ → ℝ) : Triple :=
  { X with L := X.L + axial f * u ^ m }

theorem shape_eq (d : PressureData) {m : ℕ} (hm : 2 ≤ m) :
    shape d m = trial (pre d m) m (free d m (pre d m)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨_, (Nat.sub_add_cancel hm).symm⟩
  rw [shape]; rfl

theorem before_N (d : PressureData) (m : ℕ) (X : Triple) :
    ∃ P, (beforeFree d m X).N = X.N +
      axial (fun l => 1 / (2 * d.k l)) * degreePart P m := ⟨_, rfl⟩

theorem before_L (d : PressureData) (m : ℕ) (X : Triple) :
    ∃ P, (beforeFree d m X).L = X.L -
      axial d.k * integralV (degreePart P (m-1)) := ⟨_, rfl⟩

theorem before_close (d : PressureData) {m : ℕ} (hm : 2 ≤ m) (X : Triple) :
    Close m X (beforeFree d m X) := by
  obtain ⟨P,hp⟩ := before_N d m X
  obtain ⟨Q,hq⟩ := before_L d m X
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, add_sub_cancel_left]; exact (highOrder_degreePart _ _).mul_left _
  · rw [hq, sub_sub_cancel_left]
    exact (((highOrder_integralV (highOrder_degreePart _ _)).of_le (by omega)).mul_left _).neg
  · change HighOrder m (X.T - scalar _ * degreePart (Pressure.euler d X) m - X.T)
    rw [sub_sub_cancel_left]; exact ((highOrder_degreePart _ _).mul_left _).neg

theorem trial_close (X : Triple) (m : ℕ) (f : ℝ → ℝ) : Close m X (trial X m f) := by
  refine ⟨(Close.refl m X).N, ?_, (Close.refl m X).T⟩
  change HighOrder m (X.L + axial f * u ^ m - X.L)
  rw [add_sub_cancel_left]; exact highOrder_free _ _

theorem shape_bounds (d : PressureData) (i : ℕ) :
    Close 2 (leading d) (shape d (i+1)) ∧ LowDeg (i+1) (shape d (i+1)).L := by
  induction i with
  | zero =>
    rw [shape]
    exact ⟨Close.refl _ _, LowDeg.C_mul _ (((lowDeg_X 0).C_mul _).add (lowDeg_X 1))⟩
  | succ i ih =>
    rw [shape_eq d (by omega), pre]
    change Close 2 _ (trial (beforeFree d (i+2) (shape d (i+1))) _ _) ∧ _
    refine ⟨(ih.1.trans ((before_close d (m := i+2) (by omega) _).of_le (by omega))).trans
      ((trial_close _ _ _).of_le (by omega)), ?_⟩
    refine LowDeg.add ?_ (lowDeg_C_mul_X_pow _ _ _)
    obtain ⟨P,hp⟩ := before_L d (i+2) (shape d (i+1))
    change LowDeg (i+2) (beforeFree d (i+2) (shape d (i+1))).L
    rw [hp]
    exact (ih.2.mono (by omega)).sub
      ((lowDeg_integralV (lowDeg_degreePart _ _)).C_mul _)

theorem pre_bounds (d : PressureData) {m : ℕ} (hm : 2 ≤ m) :
    Close 2 (leading d) (pre d m) ∧ coeff (pre d m).L m 0 = 0 := by
  have h := shape_bounds d (m-2)
  rw [show m - 2 + 1 = m - 1 by omega] at h
  refine ⟨h.1.trans ((before_close d hm _).of_le hm), ?_⟩
  obtain ⟨P,hp⟩ := before_L d m (shape d (m-1))
  rw [pre, hp, cf_sub, cf_axial_mul, cf_integralV_zero, mul_zero, sub_zero]
  exact h.2 _ (by rw [degree_single_add_single]; omega)

theorem cf_column (d : PressureData) (X : Triple) {m i : ℕ} (hi : i < m) :
    column d X m i = (fun _ => 1 / ((m:ℝ)+1)) *
      coeff (du (Pv d X) - dv (Pu d X)) (m-1-i) i := by
  rw [column, terminal, cf_scalar_mul, cf_degreePart, ite_eq_left (by omega)]

end

end QS.DiskRows
