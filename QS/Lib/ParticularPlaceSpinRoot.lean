module

public import QS.Lib.ParticularPlaceSpinEval
public import QS.Lib.ParticularPlaceSpinMix
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.PressurePlace.Face

open Rows Cert Formula

noncomputable section

variable {u : ℕ → ℂ} {J r E t : ℂ}

def spinPoly (r g : ℂ) :=
  (r + 1) * ((-14 * r - 6) * g ^ 2 + (95 * r ^ 2 + 109 * r + 34) * g - 4 * r ^ 2 - 6 * r - 2)

theorem spin_poly (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hu : u 27 = u 25 + E + J * u 26) (hd : spinGap E r t = 0)
    (hM : eval (spinning u J r t 1) (top (spinW 1) flat 2 0 rowM) = 0)
    (hN : eval (spinning u J r t 1) (top (spinW 1) flat 4 0 rowN) = 0) :
    spinPoly r (t ^ 2) = 0 := by
  have he := checked_ok spinN_check (args u 1 J r E t) (by simp [args]) hn hj
  rw [linear_match hu, spMix, eval_append, hN, eval_mulP _ _ _ spinN_carry, hM,
    mul_zero, add_zero] at he
  simp only [spAnswer, val, spin_gap_val, hd, zero_mul, add_zero] at he
  have hn' := left_ne_zero_of_mul_eq_one hn
  have hj' := sign_ne hj
  have hf := (mul_eq_zero.mp he.symm).resolve_left (by norm_num [power, val, args, hn', hj'])
  norm_num only [spMain, power, val, args] at hf
  unfold spinPoly
  linear_combination -hf / 4

theorem spin_root (ht : t ≠ 0) (hc : t = 0 ∨ r = -1 ∨ 2 * t ^ 2 = 9 * r + 4)
    (hn : spinPoly r (t ^ 2) = 0) :
    r = -1 ∨ (r = -2 / 3 ∧ t ^ 2 = -1) ∨ (r = -7 / 16 ∧ t ^ 2 = 1 / 32) := by
  rcases hc.resolve_left ht with h | h
  · exact .inl h
  have ha : t ^ 2 = (9 * r + 4) / 2 := by linear_combination h / 2
  rw [ha] at hn ⊢
  have he : (r + 1) ^ 2 * ((3 * r + 2) * (16 * r + 7)) = 0 := by
    unfold spinPoly at hn
    linear_combination hn / 3
  rcases mul_eq_zero.mp he with h1 | h1
  · left; exact eq_neg_of_add_eq_zero_left ((pow_eq_zero_iff two_ne_zero).mp h1)
  right
  rcases mul_eq_zero.mp h1 with h2 | h2
  · left; constructor
    · linear_combination h2 / 3
    · linear_combination 3 * h2 / 2
  · right; constructor
    · linear_combination h2 / 16
    · linear_combination 9 * h2 / 32

theorem spin_small_impossible (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    (hu : u 27 = u 25 + E + J * u 26) (hd : spinGap E r 0 = 0)
    (hp : spinPoly r (0 ^ 2) = 0) (d : ℚ) (hd0 : 0 < d) (hd1 : d < 1)
    (hc : eval (spinning u J r 1 d) (top fixedW spinZ 2 1 rowC) = 0) : False := by
  have he := checked_ok spinCO_check (args u 1 J r E d) (by simp [args]) hn hj
  rw [spinLow_match (t := 1) (d := d) hu (by norm_num [val]) rfl, hc] at he
  have hn' := left_ne_zero_of_mul_eq_one hn
  rw [spinCOpen, val] at he
  have hf := (mul_eq_zero.mp he.symm).resolve_left (by norm_num [power, val, args, hn'])
  norm_num only [val, speedDiff, power, args] at hf
  have hpoly : (r + 1) ^ 2 * (2 * r + 1) = 0 := by
    unfold spinPoly at hp
    linear_combination -hp / 2
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have h1 : (d : ℂ) ≠ 1 := by exact_mod_cast hd1.ne
  unfold spinGap at hd
  rcases mul_eq_zero.mp hpoly with ht | ht
  · rw [eq_neg_of_add_eq_zero_left ((pow_eq_zero_iff two_ne_zero).mp ht)] at hf hd
    apply mul_ne_zero h0 (sub_ne_zero.mpr h1)
    linear_combination hf + 9 * hd
  · rw [show r = -1 / 2 by linear_combination ht / 2] at hf hd
    apply pow_ne_zero 2 h0
    linear_combination 4 * hf + 36 * hd

end

end QS.PressurePlace.Face
