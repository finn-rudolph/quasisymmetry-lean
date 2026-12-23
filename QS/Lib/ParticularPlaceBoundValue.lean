module

public import QS.Lib.ParticularPlaceBoundChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Evaluate the leading M identity and the zero-V part of C. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Rows Formula Cert

noncomputable section

def boundArgs (u : ℕ → ℂ) (J V T E : ℂ) : ℕ → ℂ
  | 0 | 1 => 1
  | 5 => V
  | 12 => T
  | 19 => J
  | 27 => E
  | i => u i

def shiftCoef (u : ℕ → ℂ) (J : ℂ) := u 28 - u 30 + J * (u 29 - u 31)

variable {u : ℕ → ℂ} {J V T E : ℂ}

theorem bound_args (hb : u 26 = 0) (he : u 27 - u 25 = E) :
    (fun i => (boundModel i).val (boundArgs u J V T E)) =
      amplitudes u 1 (J * u 2) (J * u 2 * V) T 0 0 := by
  funext i
  match i with
  | 0 | 1 => norm_num [boundModel, val, amplitudes]
  | 2 | 3 | 4 | 5 | 12 | 25 | _ + 28 => rfl
  | 6 | 7 | 8 | 9 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18
  | 19 | 20 | 21 | 22 | 23 | 24 | 26 =>
    norm_num [boundModel, zeroF, val, amplitudes, rise, hb]
  | 27 =>
    change u 25 + E = u 27
    rw [← he, add_sub_cancel]

theorem bound_values (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hb : u 26 = 0) (he : u 27 - u 25 = V - 1 / 2)
    (hc : eval (amplitudes u 1 (J * u 2) (J * u 2 * V) T 0 0) (top fixedW flat 2 0 rowC) = 0)
    (hm : eval (amplitudes u 1 (J * u 2) (J * u 2 * V) T 0 0) (top fixedW flat 2 0 rowM) = 0) :
    shiftCoef u J = V ^ 2 - 2 * V / 3 + 1 / 6 ∧
    (V = 0 → u 32 / u 2 = -(2 - 4 * u 25 + 2 * u 27 - u 37) / 2) := by
  have hn' := left_ne_zero_of_mul_eq_one hn
  have ec := checked_ok fixedC_check (boundArgs u J V T (V - 1 / 2)) (by simp [boundArgs]) hn hj
  have em := checked_ok fixedM_check (boundArgs u J V T (V - 1 / 2)) (by simp [boundArgs]) hn hj
  rw [bound_args hb he, hc] at ec
  rw [bound_args hb he, hm] at em
  norm_num only [fixedC, fixedM, power, atEV, evenTerm, mixTerm, val, boundArgs] at ec em
  have hs : shiftCoef u J = V ^ 2 - 2 * V / 3 + 1 / 6 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn')
    unfold shiftCoef
    linear_combination -em / 144
  refine ⟨hs, fun h0 => ?_⟩
  subst V
  unfold shiftCoef at hs
  rw [div_eq_iff hn']
  linear_combination ec / 12 + 3 * u 2 * hs + u 2 * he

end

end QS.PressurePlace.Face
