module

public import QS.Lib.ParticularPlaceLinearTest
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Face

open Formula Cert Rows

variable {u : ℕ → ℂ} {J a Z c : ℂ}

theorem line_match {T b : Formula} {t d : ℂ}
    (ht : T.val (args u 1 J a c Z) = t) (hb : b.val (args u 1 J a c Z) = d) :
    (fun i => (lineModel T b i).val (args u 1 J a c Z)) =
      amplitudes u 1 a (2 * a) t a d := by
  have he := unitK_val (u := u) (J := J) (m := a) (d := c) (Z := Z)
    (X := x 4) (P := mul (Formula.c 2) (x 4)) (T := T) (a := x 4) (b := b)
  dsimp only at he
  rw [nom_val (x := a) (p := 2 * a) (t := t) (μ := a) (ν := d)
    rfl (by norm_num [val, args]) ht rfl hb] at he
  funext i
  by_cases hi : i = 19
  · subst i; simp [lineModel, zeroF, val, amplitudes]
  rw [lineModel, ite_eq_right hi]
  simpa only [putSign, hi, ↓reduceIte, args, val] using congrFun he i

theorem line_solve (hq : lineQ.val (args u 1 J a 0 Z) = 0)
    (hc : lineC.val (args u 1 J a 0 Z) = 0)
    (hl : lineLast.val (args u 1 J a 0 Z) = 0) (ha : a ≠ 0) :
    (Z = 0 ∧ (a ^ 2 = -1 / 9 ∨ a ^ 2 = 5 / 583)) ∨
    (4 * a ^ 2 + Z ^ 2 = 29 / 16 ∧ a ^ 2 = -3711 / 57904) := by
  norm_num only [lineLast, tri, val, val_power, args] at hl
  by_cases hz : Z = 0
  · refine .inl ⟨hz, ?_⟩
    rw [hz] at hl
    have h : (9 * a ^ 2 + 1) * (583 * a ^ 2 - 5) = 0 := by linear_combination hl / 4
    rcases mul_eq_zero.mp h with h | h
    · left; linear_combination h / 9
    right; linear_combination h / 583
  right
  rw [lineC, val] at hc
  have h := (mul_eq_zero.mp hc).resolve_left (by norm_num [val, power, args, hz, ha])
  norm_num only [lineQ, lineG, val, val_power, args] at hq h
  have hg : 4 * a ^ 2 + Z ^ 2 = 29 / 16 := by linear_combination (3 * hq - h) / 16
  refine ⟨hg, ?_⟩
  rw [show Z ^ 2 = 29 / 16 - 4 * a ^ 2 by linear_combination hg] at hl
  linear_combination (256 / (45 * 57904)) * hl

theorem line_options (ha : a ≠ 0) (hn : u 2 * u 3 = 1)
    (hq : eval (amplitudes u 1 a (2 * a) Z a a) (top jumpW flat 4 0 rowQ) = 0)
    (hc : eval (amplitudes u 1 a (2 * a) Z a a) (top jumpW flat 5 0 rowC) = 0)
    (hs : eval (amplitudes u 1 a (2 * a) Z a a) lineSum = 0) :
    (Z = 0 ∧ (a ^ 2 = -1 / 9 ∨ a ^ 2 = 5 / 583)) ∨
    (4 * a ^ 2 + Z ^ 2 = 29 / 16 ∧ a ^ 2 = -3711 / 57904) := by
  let y := args u 1 Complex.I a 0 Z
  have eq := checked_ok line_Q_test y (by simp [y, args]) hn Complex.I_sq
  have ec := checked_ok line_C_test y (by simp [y, args]) hn Complex.I_sq
  have es := checked_ok line_test y (by simp [y, args]) hn Complex.I_sq
  have he : (fun i => (lineVal i).val y) = amplitudes u 1 a (2 * a) Z a a :=
    line_match rfl rfl
  rw [he, hq, val] at eq
  rw [he, hc] at ec
  have e := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num [val, y, args, power, ha])
  rw [he, hs, lineResult, val] at es
  have f := (mul_eq_zero.mp es.symm).resolve_left (by norm_num [val, y, args, power, ha])
  rw [val, val, e, mul_zero, zero_add, val] at f
  exact line_solve e ec.symm ((mul_eq_zero.mp f).resolve_left (by norm_num [val])) ha

end QS.PressurePlace.Face
