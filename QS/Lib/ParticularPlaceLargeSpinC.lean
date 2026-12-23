module

public import QS.Lib.ParticularPlaceLargeTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Cert

def crossX := weight 1 0 1

def crossD := weight 0 1 1

def crossVal :=
  let a := x 4
  let z := add a (c 1)
  unitK (nominal a z (x 12) a z)

def crossC :=
  mul (mul (mul (c (-12)) (power (x 12) 3)) (x 4)) (add (mul (c 18) (x 4)) (c 13))

theorem cross_c : good crossX crossD 3 5 rowC = true := by decide +kernel

theorem cross_c_value : check crossVal 39 (top crossX crossD 3 5 rowC) crossC = true := by
  decide +kernel

theorem cross_c_zero {u : ℕ → ℂ} {Z : ℂ} {a : ℚ} (ha : 0 < a)
    (hc : eval (amplitudes u 1 a ((a : ℂ) + 1) Z a ((a : ℂ) + 1)) (top crossX crossD 3 5 rowC)
      = 0) : Z = 0 := by
  have he := check_ok cross_c_value (args u 1 0 a 0 Z)
  have hm : (fun i => (crossVal i).val (args u 1 0 a 0 Z)) =
      amplitudes u 1 a ((a : ℂ) + 1) Z a ((a : ℂ) + 1) := by
    unfold crossVal
    rw [unitK_val, nom_val (x := a) (p := (a : ℂ) + 1) (t := Z) (μ := a) (ν := (a : ℂ) + 1)
      rfl (by norm_num [val, args]) rfl rfl (by norm_num [val, args])]
    funext i
    by_cases hi : i = 19
    · subst i; rfl
    simp [putSign, hi]
  rw [hm, hc] at he
  have h1 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2 : 18 * (a : ℂ) + 13 ≠ 0 := by exact_mod_cast (by linarith : 18 * a + 13 ≠ 0)
  by_contra hz
  norm_num [crossC, power, val, args, h1, h2, hz] at he

end QS.PressurePlace.Face
