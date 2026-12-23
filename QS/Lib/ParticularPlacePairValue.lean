module

public import QS.Lib.ParticularPlacePairChart
public import QS.Lib.ParticularPlacePairTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace.Face

open Rows Formula Cert

theorem both_match (u : ℕ → ℂ) (J A B : ℂ) :
    (fun i => (bothModel i).val (args u 1 J A B 1)) =
      putSign J (bothData u (J * u 2) A B) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | 19 | 20 | 21 | 22 | 23 | 24 =>
    norm_num [bothModel, jetF_val, val, bothData, args, putSign]
  | i + 25 =>
    have h2 : ¬i + 25 < 2 := by omega
    have h4 : i + 25 ≠ 4 := by omega
    have h12 : ¬i + 25 < 12 := by omega
    have h19 : ¬i + 25 < 19 := by omega
    have h25 : ¬i + 25 < 25 := by omega
    simp only [bothModel, bothData, h2, h4, h12, h19, h25, and_false, ↓reduceIte, putSign,
      show i + 25 ≠ 19 by omega, val]
    rfl

theorem both_impossible {u : ℕ → ℂ} {J : ℂ} {a b : ℚ} (hj : J ^ 2 = -1)
    (hn : u 2 * u 3 = 1) (ha : -2 < a) (hd : a + b < 2)
    (hq : eval (putSign J (bothData u (J * u 2) a b)) (bothTop 8 rowQ) = 0)
    (hc : eval (putSign J (bothData u (J * u 2) a b)) (bothTop 10 rowC) = 0) : False := by
  have eq := checked_ok both_q_test (args u 1 J a b 1) (by simp [args]) hn hj
  have ec := checked_ok both_c_test (args u 1 J a b 1) (by simp [args]) hn hj
  rw [both_match, hq, bothQ, val] at eq
  rw [both_match, hc, bothC, val] at ec
  have h2 := left_ne_zero_of_mul_eq_one hn
  have e := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num [val, args, power, h2])
  have f := (mul_eq_zero.mp ec.symm).resolve_left (by norm_num [val, args, power, h2])
  norm_num only [val, args, val_power] at e f
  let d := a + b
  have h1 : (d : ℂ) ^ 2 - d - 2 - a = 0 := by
    unfold d; push_cast; linear_combination e
  have h3 : 6 * (a : ℂ) ^ 2 + 6 * a * (d : ℂ) ^ 2 - 57 * a * (d : ℂ) + 137 * a -
      3 * (d : ℂ) ^ 3 + 40 * (d : ℂ) ^ 2 - 193 * d + 250 = 0 := by
    unfold d; push_cast; linear_combination f
  have he : (a : ℂ) = (d : ℂ) ^ 2 - d - 2 := by linear_combination -h1
  rw [he] at h3
  have ht : (d : ℂ) * (d - (2 : ℂ)) * (2 * (d : ℂ) ^ 2 - 9 * d + 16) = 0 := by
    linear_combination h3 / 6
  have ht' : d * (d - 2) * (2 * d ^ 2 - 9 * d + 16) = 0 := by exact_mod_cast ht
  have hh : 2 * d ^ 2 - 9 * d + 16 ≠ 0 := by nlinarith [sq_nonneg (4 * d - 9)]
  have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp ht').resolve_right hh)).resolve_right
    (sub_ne_zero.mpr hd.ne)
  rw [h0] at he
  have hh' : a = -2 := by exact_mod_cast (by push_cast at he; linear_combination he : (a : ℂ) = -2)
  exact ha.ne hh'.symm

end QS.PressurePlace.Face
