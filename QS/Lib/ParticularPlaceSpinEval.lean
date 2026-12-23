module

public import QS.Lib.ParticularPlaceSpinLow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Formula

noncomputable section

variable {u : ℕ → ℂ} {J r E Z t d : ℂ}

def spinning (u : ℕ → ℂ) (J r t d : ℂ) :=
  amplitudes u 1 (J * u 2) (J * u 2 * (r + 1)) t 0 (J * u 2 * r * d)

def spinGap (E r t : ℂ) := 2 * E - 2 * r - 1 - (2 + 8 * r) * t ^ 2

theorem spinLow_match {T D : Formula} (hu : u 27 = u 25 + E + J * u 26)
    (ht : T.val (args u 1 J r E Z) = t) (hd : D.val (args u 1 J r E Z) = d) :
    (fun i => (spinLow T D i).val (args u 1 J r E Z)) = spinning u J r t d := by
  funext i
  match i with
  | 0 | 1 => norm_num [spinLow, unitK, val, spinning, amplitudes]
  | 2 | 3 | 4 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | _ + 28 => rfl
  | 19 => norm_num [spinLow, zeroF, val, spinning, amplitudes]
  | 27 => exact hu.symm
  | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
    norm_num [spinLow, unitK, nominal, jetF_val, val, ht, hd, args, zeroF, spinning, amplitudes]

theorem spin_gap_val : spinDiff.val (args u 1 J r E t) = spinGap E r t := by
  norm_num [spinDiff, speedDiff, power, val, args, spinGap]
  ring

theorem linear_match (hu : u 27 = u 25 + E + J * u 26) :
    (fun i => (linearSpin i).val (args u 1 J r E t)) = spinning u J r t 1 :=
  spinLow_match hu rfl (by norm_num [val])

theorem spin_gap (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hu : u 27 = u 25 + E + J * u 26)
    (hQ : eval (spinning u J r t 1) (top (spinW 1) flat 2 0 rowQ) = 0) :
    spinGap E r t = 0 := by
  have he := checked_ok spinQ_check (args u 1 J r E t) (by simp [args]) hn hj
  rw [linear_match hu, hQ, spinQ, val, spin_gap_val] at he
  have hn' := left_ne_zero_of_mul_eq_one hn
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num [power, val, args, hn'])

theorem spin_choice (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hu : u 27 = u 25 + E + J * u 26) (hd : spinGap E r t = 0)
    (hC : eval (spinning u J r t 1) (top (spinW 1) flat 3 0 rowC) = 0) :
    t = 0 ∨ r = -1 ∨ 2 * t ^ 2 = 9 * r + 4 := by
  have he := checked_ok spinC_check (args u 1 J r E t) (by simp [args]) hn hj
  rw [linear_match hu, hC] at he
  simp only [spinC, val, spin_gap_val, hd, mul_zero, add_zero] at he
  have hn' := left_ne_zero_of_mul_eq_one hn
  by_cases ht : t = 0
  · exact .inl ht
  right
  have hf := (mul_eq_zero.mp he.symm).resolve_left (by norm_num [power, val, args, hn', ht])
  rw [mul_eq_zero] at hf
  norm_num [val, args, power] at hf
  rcases hf with hf | hf
  · left; linear_combination hf
  · right; linear_combination hf

end

end QS.PressurePlace.Face
