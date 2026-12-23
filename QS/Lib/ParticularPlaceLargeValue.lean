module

public import QS.Lib.ParticularPlaceLargeTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace.Face

open Cert Formula

variable {u : ℕ → ℂ} {V A Z : ℂ} {a : ℚ}

theorem large_match :
    (fun i => (largeModel i).val (args u 1 0 V A Z)) =
      amplitudes u 1 1 (1 + V) Z A (2 * (A + V)) := by
  unfold largeModel
  rw [unitK_val, nom_val (x := 1) (p := 1 + V) (t := Z) (μ := A) (ν := 2 * (A + V))
    (by norm_num [val]) (by norm_num [val, args]) rfl rfl (by norm_num [val, args])]
  funext i
  by_cases hi : i = 19
  · subst i; rfl
  simp [putSign, hi]

theorem large_value (ha : a < -2 ∨ 0 < a) (hA : A = a * V)
    (hr : 2 * u 2 * Z = A - 1)
    (hq : eval (amplitudes u 1 1 (1 + V) Z A (2 * (A + V))) (top leftW largeW 8 6 rowQ) = 0)
    (hc : eval (amplitudes u 1 1 (1 + V) Z A (2 * (A + V))) (top leftW largeW 10 8 rowC) = 0) :
    A = 1 := by
  by_contra h1
  have hz : Z ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hr
    exact h1 (sub_eq_zero.mp hr.symm)
  have eq := check_ok large_q (args u 1 0 V A Z)
  have ec := check_ok large_c (args u 1 0 V A Z)
  rw [large_match, hq, largeQ, val] at eq
  rw [large_match, hc, largeC, val] at ec
  have e := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num [val, args, power, hz])
  have f := (mul_eq_zero.mp ec.symm).resolve_left (by norm_num [val, args, power, hz])
  norm_num only [largeTerm, val, val_power, args] at e f
  have he : 26 * V + 31 * A = 0 := by linear_combination 4 * e - f - 5 * hr
  have hh : 26 + 31 * (a : ℂ) ≠ 0 := by
    exact_mod_cast (by rcases ha with h | h <;> linarith : 26 + 31 * a ≠ 0)
  have hv : V = 0 := by
    apply mul_left_cancel₀ hh
    linear_combination he - 31 * hA
  rw [hv, mul_zero] at hA
  rw [hv, hA] at e
  rw [hA] at hr
  exact one_ne_zero (α := ℂ) (by linear_combination 2 * e + 3 * hr)

end QS.PressurePlace.Face
