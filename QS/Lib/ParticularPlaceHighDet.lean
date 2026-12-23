module

public import QS.Lib.ParticularPlaceHighEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace QS.PressurePlace.Face

open Formula Cert Rows

theorem high_eliminate {a Z B : ℂ}
    (hq : (8 * a ^ 2 + 40 * a + 32) * Z + (a * B + (2 * a + 4)) = 0)
    (hc : (152 * a ^ 3 + 216 * a ^ 2 - 64) * Z +
      (3 * a ^ 2 * B + (a ^ 2 - 4 * a - 8)) = 0)
    (hm : (1754 * a ^ 4 + 4864 * a ^ 3 + 3728 * a ^ 2 - 96 * a - 768) * Z +
      ((40 * a ^ 3 + 45 * a ^ 2) * B + (50 * a ^ 3 + 85 * a ^ 2 - 60 * a - 96)) = 0) :
    -9 * a ^ 2 * (a + 2) * (185 * a ^ 3 + 378 * a ^ 2 + 216 * a + 32) = 0 := by
  linear_combination a * (409 * a ^ 4 + 444 * a ^ 3 - 732 * a ^ 2 - 1136 * a - 288) * hq +
    3 * (239 * a ^ 4 + 484 * a ^ 3 + 108 * a ^ 2 - 256 * a - 128) * hc -
    16 * (a + 1) * (4 * a ^ 2 - a - 2) * hm

theorem high_cubic {a : ℚ} (ha : a < -2 ∨ 0 < a) :
    185 * a ^ 3 + 378 * a ^ 2 + 216 * a + 32 ≠ 0 := by
  rcases ha with h | h
  · have he : 185 * a ^ 3 + 378 * a ^ 2 + 216 * a + 32 =
        - (185 * (-2 - a) ^ 3 + 732 * (-2 - a) ^ 2 + 924 * (-2 - a) + 368) := by ring
    have h1 : 0 < -2 - a := by linarith
    rw [he, neg_ne_zero]
    exact ne_of_gt (by positivity)
  exact ne_of_gt (by positivity)

theorem high_impossible {a : ℚ} {J Z : ℂ} {u : ℕ → ℂ}
    (ha : a < -2 ∨ 0 < a) (hj : J ^ 2 = -1) (hn : u 2 * u 3 = 1)
    (hq : eval (putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a (2 - (a : ℂ))))
      (top highR highD 6 2 (signPoly rowQ)) = 0)
    (hc : eval (putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a (2 - (a : ℂ))))
      (top highR highD 8 3 (signPoly rowC)) = 0)
    (hm : eval (putSign J (amplitudes u 1 a ((a : ℂ) + 1) Z a (2 - (a : ℂ))))
      (top highR highD 8 4 (signPoly rowM)) = 0) : False := by
  have eq := checked_ok high_checkQ (args u 1 J a 0 Z) (by simp [args]) hn hj
  have ec := checked_ok high_checkC (args u 1 J a 0 Z) (by simp [args]) hn hj
  have em := checked_ok high_checkM (args u 1 J a 0 Z) (by simp [args]) hn hj
  have hd : (highOffset 2).val (args u 1 J a 0 Z) = 2 - (a : ℂ) := by
    norm_num [highOffset, val, args, sub_eq_add_neg]
  rw [high_match hd, hq, highEndQ, val] at eq
  rw [high_match hd, hc, highEndC, val] at ec
  rw [high_match hd, hm, highEndM, val] at em
  have h1 : (a : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by rcases ha with h | h <;> linarith : a + 1 ≠ 0)
  have h2 : (a : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (by rcases ha with h | h <;> linarith : a + 2 ≠ 0)
  have h3 : (a : ℂ) ≠ 0 := by exact_mod_cast (by rcases ha with h | h <;> linarith : a ≠ 0)
  have e := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num [val, args, h3])
  have f := (mul_eq_zero.mp ec.symm).resolve_left (by norm_num [val, args, h1, sign_ne hj])
  have g := (mul_eq_zero.mp em.symm).resolve_left (by norm_num [val, args, h1])
  norm_num only [val, args, tri, val_power] at e f g
  have he := high_eliminate (a := a) (Z := Z) (B := highParam.val (args u 1 J a 0 Z))
    (by linear_combination e) (by linear_combination f) (by linear_combination g)
  have ht := (mul_eq_zero.mp he).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 h3)) h2)
  exact high_cubic ha (by exact_mod_cast ht)

end QS.PressurePlace.Face
