module

public import QS.Defs.PressureArc
import QS.Lib.PressureInputSources
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Removing the two degree-four pairs leaves every column through m = 4
and every solved displacement through that degree literally unchanged.
This is global and uses neither regularity nor any differential equation. -/

public section

namespace QS.Quartic

open Pressure PressureInput

private theorem radial_diff (d : PressureData) :
    LowZero 4 (radial d - radial (d.without 4)) := by
  unfold radial
  rw [show (d.without 4).profiles = d.profiles from rfl, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine lowZero_finset_sum _ _ fun j _ => ?_
  by_cases hj : j = 4
  · subst j
    exact (lowZero_transported _ _).sub (lowZero_transported _ _)
  · have he : transported (d.without 4).modes j = transported d.modes j := by
      simp only [transported, PressureData.without, TransportPairs.without, ite_eq_right hj]
    rw [he, sub_self]
    exact fun i k _ => by simp

private theorem radial_rev (d : PressureData) :
    LowZero 4 (radial (d.without 4) - radial d) := by
  rw [← neg_sub]
  exact (radial_diff d).neg

private theorem diff_Pu (d : PressureData) (X : Triple) :
    LowZero 5 (Pu d X - Pu (d.without 4) X) := by
  have he : Pu d X - Pu (d.without 4) X =
      density d.profiles * (u * (radial (d.without 4) - radial d)) := by
    unfold Pu
    rw [show W (d.without 4) X = W d X from rfl,
      show (d.without 4).profiles = d.profiles from rfl]
    rw [sub_sub_sub_cancel_left, ← mul_sub, sub_sub_sub_cancel_right, ← mul_sub]
  rw [he]
  exact (lowZero_u.mul (radial_rev d)).mul_left _

private theorem diff_Pv (d : PressureData) (X : Triple) :
    LowZero 5 (Pv d X - Pv (d.without 4) X) := by
  have he : Pv d X - Pv (d.without 4) X =
      density d.profiles * (v * (radial (d.without 4) - radial d)) := by
    unfold Pv
    rw [show W (d.without 4) X = W d X from rfl,
      show (d.without 4).profiles = d.profiles from rfl]
    rw [sub_sub_sub_cancel_left, ← mul_sub, add_sub_add_right_eq_sub, ← mul_sub]
  rw [he]
  exact (lowZero_v.mul (radial_rev d)).mul_left _

private theorem degree_eq {p q : Poly} {m n : ℕ} (h : LowZero n (p - q)) (hm : m < n) :
    degreePart p m = degreePart q m := by
  ext e l
  simp only [degreePart, MvPolynomial.coeff_homogeneousComponent]
  split_ifs with he
  · have hv := h.coeff e (by omega)
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at hv
    rw [hv]
  · rfl

private theorem lower_euler (d : PressureData) (X : Triple) {m : ℕ} (hm : m ≤ 5) :
    degreePart (euler d X) m = degreePart (euler (d.without 4) X) m := by
  apply degree_eq (n := 6) _ (by omega)
  unfold euler
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  exact (lowZero_u.mul (diff_Pu d X)).add (lowZero_v.mul (diff_Pv d X))

theorem lower_before (d : PressureData) (X : Triple) {m : ℕ} (hm : m ≤ 5) :
    beforeFree d m X = beforeFree (d.without 4) m X := by
  unfold beforeFree
  rw [lower_euler d X hm]
  rfl

private theorem lower_terminal (d : PressureData) (X : Triple) {m : ℕ} (hm : m ≤ 4) :
    terminal d X m = terminal (d.without 4) X m := by
  unfold terminal
  refine congrArg (fun f : Poly => scalar (1 / ((m : ℝ) + 1)) * f) ?_
  apply degree_eq (n := 4) _ (by omega)
  rw [sub_sub_sub_comm, du, du, dv, dv, ← map_sub, ← map_sub]
  exact (diff_Pv d X).du.sub (diff_Pu d X).dv

private theorem lower_advance (d : PressureData) (X : Triple) {m : ℕ} (hm : m ≤ 4) :
    advance d m X = advance (d.without 4) m X := by
  have he : ∀ Y, free d m Y = free (d.without 4) m Y := by
    intro Y
    funext l
    unfold free column
    rw [lower_terminal d Y hm]
    rfl
  unfold advance
  rw [lower_before d X (hm.trans (by decide)), funext he]

theorem lower_shape (d : PressureData) : ∀ m : ℕ, m ≤ 4 → shape d m = shape (d.without 4) m
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, hm => by
    rw [shape, shape, lower_shape d (m + 1) (by omega), lower_advance d _ hm]

theorem lower_C (d : PressureData) {m : ℕ} (hm : m ≤ 4) (i : ℕ) :
    C d m i = C (d.without 4) m i := by
  unfold C column
  rw [lower_shape d m hm, lower_terminal d _ hm]

theorem lower_Q (d : PressureData) {m : ℕ} (hm : m ≤ 4) :
    Q d m = Q (d.without 4) m := by
  funext l
  unfold Q
  rw [lower_C d hm]
  rfl

theorem lower_P5 (d : PressureData) (J : Set ℝ) :
    P5 d J ↔ P5 (d.without 4) J := by
  unfold P5 P4
  rw [lower_Q d (m := 2) (by decide), lower_C d (m := 3) (by decide),
    lower_Q d (m := 3) (by decide), lower_C d (m := 4) (by decide),
    lower_C d (m := 4) (by decide), lower_Q d (m := 4) (by decide)]
  rfl

end QS.Quartic
