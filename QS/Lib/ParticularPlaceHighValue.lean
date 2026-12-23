module

public import QS.Lib.ParticularPlaceHighTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace.Face

open Formula Cert

variable {u : ℕ → ℂ} {J Z A B : ℂ} {a d : ℚ}

theorem high_match {q : Formula} {C : ℂ} (hq : q.val (args u 1 J A B Z) = C) :
    (fun i => (highVal q i).val (args u 1 J A B Z)) =
      putSign J (amplitudes u 1 A (A + 1) Z A C) := by
  unfold highVal
  rw [unitK_val]
  exact nom_val rfl (by norm_num [val, args]) rfl rfl hq

theorem high_exclude (ha : a < -2) (hj : J ^ 2 = -1)
    (hc : eval (putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a ((a : ℂ) + 2)))
      (top highA crossD 8 5 (signPoly rowC)) = 0) : Z = 0 := by
  have he := check_ok high_c_check (args u 1 J a 0 Z)
  rw [high_match (C := (a : ℂ) + 2) (by norm_num [val, args]), hc] at he
  have h1 : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : a + 1 ≠ 0)
  have h2 : 3 * (a : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : 3 * a + 2 ≠ 0)
  have h3 : 3 * (a : ℂ) ^ 2 + (-8 * a + -4) ≠ 0 := by
    exact_mod_cast (by nlinarith : 3 * a ^ 2 + (-8 * a + -4) ≠ 0)
  by_contra hz
  norm_num [highC, val, args, power, h1, h2, hz, sign_ne hj] at he
  exact h3 (by linear_combination he)

theorem high_profile (ha : a < -2) (hj : J ^ 2 = -1) (hn : u 2 * u 3 = 1)
    (hq : eval (putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a (-(a : ℂ))))
      (top (highW (-2)) (wt 0 1 1 1 (-1)) 4 2 (signPoly rowQ)) = 0)
    (hc : eval (putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a (-(a : ℂ))))
      (top (highW (-2)) (wt 0 1 1 1 (-1)) 6 3 (signPoly rowC)) = 0) :
    Z = 0 ∧ u 35 ^ 2 - 3 * J * u 26 = 0 := by
  have eq := checked_ok high_q0_check (args u 1 J a 0 Z) (by simp [args]) hn hj
  have ec := checked_ok high_c0_check (args u 1 J a 0 Z) (by simp [args]) hn hj
  have hd : (mul (c (-1)) (x 4)).val (args u 1 J a 0 Z) = -(a : ℂ) := by norm_num [val, args]
  rw [high_match hd, hq, highQ0, val] at eq
  rw [high_match hd, hc, highC0, val] at ec
  have h1 : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : a + 1 ≠ 0)
  have h2 : 3 * (a : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : 3 * a + 2 ≠ 0)
  have h3 : (a : ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
  have e := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num [val, args, h1, h3])
  have f := (mul_eq_zero.mp ec.symm).resolve_left (by norm_num [val, args, sign_ne hj, h1, h3])
  norm_num only [val, args, stepK, val_power] at e f
  have hz : Z = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (7 : ℂ) ≠ 0 by norm_num) h3) h2)
    linear_combination f + (a - 1) * e
  rw [hz] at e
  exact ⟨hz, by linear_combination -e⟩

theorem high_mid (ha : a < -2) (hd : 0 < d) (hj : J ^ 2 = -1) (hz : Z ≠ 0)
    (hq : eval (putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a ((d : ℂ) - a)))
      (top3 (highW (-2)) normW (wt 0 1 1 1 (-1)) 4 (-1) 2 (cut (signPoly rowQ))) = 0)
    (hc : eval (putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a ((d : ℂ) - a)))
      (top3 (highW (-2)) normW (wt 0 1 1 1 (-1)) 6 (-1) 3 (cut (signPoly rowC))) = 0) : False := by
  have eq := check_ok high_mid_q_check (args u 1 J a d Z)
  have ec := check_ok high_mid_c_check (args u 1 J a d Z)
  have hh : (add (x 5) (mul (c (-1)) (x 4))).val (args u 1 J a d Z) = (d : ℂ) - a := by
    norm_num [val, args, sub_eq_add_neg]
  rw [high_match hh, hq, highMidQ, val] at eq
  rw [high_match hh, hc, highMidC, val] at ec
  have h1 : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : a + 1 ≠ 0)
  have h2 : 13 * (a : ℂ) + 8 ≠ 0 := by exact_mod_cast (by linarith : 13 * a + 8 ≠ 0)
  have h3 : (a : ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
  have e := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num [val, args, h1, hz])
  have f := (mul_eq_zero.mp ec.symm).resolve_left (by norm_num [val, args, sign_ne hj, h1, hz])
  norm_num only [val, args, val_power] at e f
  have he : (d : ℂ) = -a / 2 := by
    have h4 : (d : ℂ) + -2 * a + -2 ≠ 0 := by exact_mod_cast (by linarith : d + -2 * a + -2 ≠ 0)
    linear_combination ((mul_eq_zero.mp e).resolve_right h4) / 2
  rw [he] at f
  exact (mul_ne_zero (pow_ne_zero 2 h3) h2) (by linear_combination 2 * f / 9)

end QS.PressurePlace.Face
