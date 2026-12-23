module

public import QS.Lib.ParticularPlaceSublineTest
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

namespace QS.PressurePlace.Face

open Formula Cert Rows

theorem side_sign {a g : ℂ}
    (hg : (6 * a ^ 2 + 10 * a) * g = 6 * a ^ 2 + 14 * a + 9)
    (hf : g ^ 2 * (a * (5 * a ^ 2 - 36 * a - 70)) +
      (g * (52 * a ^ 3 + 186 * a ^ 2 + 221 * a + 95) - (a + 1) ^ 2 * (a + 4)) = 0) :
    3 * a * (2 * a + 1) * (2 * a + 3) *
      (168 * a ^ 4 + 780 * a ^ 3 + 1367 * a ^ 2 + 1076 * a + 320) = 0 := by
  linear_combination (6 * a ^ 2 + 10 * a) ^ 2 * hf -
    ((a * (5 * a ^ 2 - 36 * a - 70)) *
      ((6 * a ^ 2 + 10 * a) * g + (6 * a ^ 2 + 14 * a + 9)) +
      (6 * a ^ 2 + 10 * a) * (52 * a ^ 3 + 186 * a ^ 2 + 221 * a + 95)) * hg

theorem side_match {u : ℕ → ℂ} {J a Z : ℂ} :
    (fun i => (sideModel i).val (args u 1 J a 0 Z)) =
      amplitudes u 1 a (a + 1) Z a 1 := by
  have he := unitK_val (u := u) (J := J) (m := a) (d := 0) (Z := Z)
    (X := x 4) (P := add (x 4) (c 1)) (T := x 12) (a := x 4) (b := c 1)
  dsimp only at he
  rw [nom_val (x := a) (p := a + 1) (t := Z) (μ := a) (ν := 1)
    rfl (by norm_num [val, args]) rfl rfl (by norm_num [val])] at he
  funext i
  by_cases hi : i = 19
  · subst i; simp [sideModel, zeroF, val, amplitudes]
  rw [sideModel, ite_eq_right hi]
  simpa only [putSign, hi, ↓reduceIte, args, val] using congrFun he i

theorem no_side {u : ℕ → ℂ} {a : ℚ} {Z : ℂ} (ha : 0 < a) (hn : u 2 * u 3 = 1)
    (hq : eval (amplitudes u 1 a ((a : ℂ) + 1) Z a 1) (top jumpW sideW 4 2 rowQ) = 0)
    (hc : eval (amplitudes u 1 a ((a : ℂ) + 1) Z a 1) (top jumpW sideW 5 3 rowC) = 0)
    (hs : eval (amplitudes u 1 a ((a : ℂ) + 1) Z a 1) sideSum = 0) : False := by
  let y := args u 1 Complex.I a 0 Z
  have eq := checked_ok side_Q_test y (by simp [y, args]) hn Complex.I_sq
  have ec := checked_ok side_C_test y (by simp [y, args]) hn Complex.I_sq
  have es := checked_ok side_test y (by simp [y, args]) hn Complex.I_sq
  unfold y at eq ec es
  rw [side_match, hq, val] at eq
  have h1 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : sideQ.val y = 0 := (mul_eq_zero.mp eq.symm).resolve_left h1
  rw [side_match, hs, sideResult, val, val, e, mul_zero, zero_add, val] at es
  have f := (mul_eq_zero.mp es.symm).resolve_left (by norm_num [val])
  norm_num only [sideLast, tri, val, val_power, args] at f
  by_cases hz : Z = 0
  · rw [hz] at f
    have he : ((a : ℂ) + 1) ^ 2 * ((a : ℂ) + 4) = 0 := by linear_combination -f
    have he' : (a + 1) ^ 2 * (a + 4) ≠ 0 := ne_of_gt (by positivity)
    exact he' (by exact_mod_cast he)
  rw [side_match, hc, sideC, val] at ec
  have g := (mul_eq_zero.mp ec.symm).resolve_left (by norm_num [val, args, hz])
  unfold y at e
  norm_num only [sideQ, tri, val, val_power, args] at e g
  have he := side_sign (a := a) (g := Z ^ 2)
    (by linear_combination 3 * (a : ℂ) * e - g) (by linear_combination f)
  have hd : 3 * a * (2 * a + 1) * (2 * a + 3) *
      (168 * a ^ 4 + 780 * a ^ 3 + 1367 * a ^ 2 + 1076 * a + 320) ≠ 0 :=
    ne_of_gt (by positivity)
  exact hd (by exact_mod_cast he)

end QS.PressurePlace.Face
