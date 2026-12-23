module

public import QS.Lib.ParticularPlaceSpeedLow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Face

open Formula Cert

variable {u : ℕ → ℂ} {b Z : ℂ}

theorem model_unit {X P T a c : Formula} {A B C D E : ℂ}
    (hX : X.val (args u 1 0 b 0 Z) = A) (hP : P.val (args u 1 0 b 0 Z) = B)
    (hT : T.val (args u 1 0 b 0 Z) = C) (ha : a.val (args u 1 0 b 0 Z) = D)
    (hc : c.val (args u 1 0 b 0 Z) = E) :
    (fun i => (unitK (nominal X P T a c) i).val (args u 1 0 b 0 Z)) =
      amplitudes u 1 A B C D E := by
  rw [unitK_val, nom_val hX hP hT ha hc]
  funext i
  by_cases hi : i = 19
  · subst i; rfl
  simp [putSign, hi]

theorem below_false (hb : b ≠ 0)
    (hq : eval (amplitudes u 1 0 1 Z b 1) (top belowW belowV 2 2 rowQ) = 0)
    (hc : eval (amplitudes u 1 0 1 Z b 1) (top belowW belowV 3 2 rowC) = 0)
    (hd : 3 * b + 9 ≠ 0) : False := by
  have he : (fun i => (belowModel i).val (args u 1 0 b 0 Z)) =
      amplitudes u 1 0 1 Z b 1 := by
    funext i
    match i with
    | 2 | 3 | 19 | 20 | 21 | 22 | 23 | 24 | _ + 25 => rfl
    | 9 | 10 | 11 | 16 | 17 | 18 =>
      norm_num [belowModel, nominal, jetF_val, val, args, amplitudes]
    | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 12 | 13 | 14 | 15 =>
      norm_num [belowModel, unitK, model, zeroF, val, args, amplitudes, rise] <;> ring_nf <;> simp
  have eq := check_ok below_q_check (args u 1 0 b 0 Z)
  have ec := check_ok below_c_check (args u 1 0 b 0 Z)
  rw [he, hq] at eq
  rw [he, hc] at ec
  norm_num only [belowQ, belowC, power, args, val] at eq ec
  have hq' := (mul_eq_zero.mp eq.symm).resolve_left (by simp [hb])
  have hz : Z ≠ 0 := by rintro rfl; norm_num at hq'
  have hc' := (mul_eq_zero.mp ec.symm).resolve_left (by simp [hz])
  apply hd
  linear_combination hc' - 4 * b * hq'

theorem jump_value (hb : b ≠ 0)
    (hq : 4 * b ^ 2 + 4 * Z ^ 2 + 1 = 0)
    (hc : eval (amplitudes u 1 0 b Z b b) (top jumpW flat 5 0 rowC) = 0) :
    Z = 0 ∧ b ^ 2 = -1 / 4 := by
  have he : (fun i => (jumpModel i).val (args u 1 0 b 0 Z)) = amplitudes u 1 0 b Z b b :=
    model_unit (by norm_num [zeroF, val]) rfl rfl rfl rfl
  have ec := check_ok jump_c_check (args u 1 0 b 0 Z)
  rw [he, hc] at ec
  norm_num only [jumpC, power, args, val] at ec
  have hz : Z = 0 := by
    by_contra hz
    have hh := (mul_eq_zero.mp ec.symm).resolve_left (by simp [hb, hz])
    exact one_ne_zero (α := ℂ) (by linear_combination (4 * hh - hq) / 3)
  rw [hz] at hq
  exact ⟨hz, by linear_combination hq / 4⟩

end QS.PressurePlace.Face
