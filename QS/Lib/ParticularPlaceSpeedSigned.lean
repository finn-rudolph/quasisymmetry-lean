module

public import QS.Lib.ParticularPlaceSpeedLow
public import QS.Lib.ParticularPlaceSignedFace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Signed leading C for speed of exponent b > 1. We use
p−JY with amplitude Z in the second jet family. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Formula

def superW := weight 0 1 (-1)

def superModel :=
  unitK (nominal zeroF (c 1) (x 12) (x 4) (add (c 2) (mul (c (-1)) (x 4))))

def superC :=
  let b := x 4
  let u := add (add (mul (c 8) (power b 3)) (mul (c 32) (power b 2)))
    (add (mul (c (-24)) b) (c (-32)))
  let w := add (power b 2) (add (mul (c (-5)) b) (c (-4)))
  mul (mul (c 12) (x 19)) (add (mul (x 12) u) w)

theorem super_c_bound : good jumpW superW 5 3 (signPoly rowC) = true := by decide +kernel

theorem super_c_check :
    check superModel 39 (top jumpW superW 5 3 (signPoly rowC)) superC = true := by decide +kernel

theorem super_false {u : ℕ → ℂ} {J : ℂ} {b : ℚ}
    (hj : J ^ 2 = -1) (hb : 1 < b)
    (hc : eval (putSign J (amplitudes u 1 0 1 (-1 / 8) b (2 - b)))
      (top jumpW superW 5 3 (signPoly rowC)) = 0) : False := by
  have he := check_ok super_c_check (args u 1 J b 0 (-1 / 8))
  unfold superModel at he
  rw [unitK_val, nom_val (x := 0) (p := 1) (μ := b) (ν := 2 - b)
    (by norm_num [zeroF, val]) (by norm_num [val]) (show (x 12).val (args u 1 J b 0 (-1 / 8))
      = -1 / 8 by rfl) rfl (by norm_num [val, args]; ring), hc] at he
  norm_num only [superC, power, val, args] at he
  have hf : (b : ℂ) * (b + 1) * (b + 2) = 0 := by
    apply mul_left_cancel₀ (sign_ne hj)
    linear_combination he / 12
  have h1 : 0 < b * (b + 1) * (b + 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  exact h1.ne' (by exact_mod_cast hf)

end QS.PressurePlace.Face
