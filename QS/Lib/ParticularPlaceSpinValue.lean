module

public import QS.Lib.ParticularPlaceSpinHigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace.Face

open Rows Cert Formula

variable {u : ℕ → ℂ} {X L Z n D : ℂ}

theorem spin_match {b : Formula} (q : ℂ) (hb : b.val (args u 1 q X L Z) = D) :
    (fun i => (spinModel b i).val (args u 1 q X L Z)) =
      amplitudes u 1 X (X + L) Z 0 (L * D) := by
  have he := unitK_val (u := u) (J := q) (m := X) (d := L) (Z := Z)
    (X := x 4) (P := add (x 4) (x 5)) (T := x 12) (a := zeroF) (b := mul (x 5) b)
  dsimp only at he
  rw [nom_val (by rfl) (by rfl) (by rfl) (by simp [zeroF, val] : zeroF.val (args u 1 q X L Z) = 0)
    (show (mul (x 5) b).val (args u 1 q X L Z) = L * D by rw [val, hb]; rfl)] at he
  funext i
  by_cases hi : i = 19
  · subst i; simp [spinModel, zeroF, val, amplitudes]
  rw [spinModel, ite_eq_right hi]
  simpa only [putSign, hi, ↓reduceIte, args, val] using congrFun he i

theorem no_high (hn : n ≠ 0) (hr : X ^ 2 + n ^ 2 + 2 * n * Z = 0)
    (hq : -16 * L ^ 2 + 22 * (L * X) + (6 * (Z * n) + (-1 * n ^ 2 + 2 * X ^ 2)) = 0)
    (hc : -32 * L ^ 2 + 70 * (L * X) + (22 * (Z * n) + (-1 * n ^ 2 + 9 * X ^ 2)) = 0)
    (hm : -688 * L ^ 2 + 786 * (L * X) + (186 * (Z * n) + (-29 * n ^ 2 + 71 * X ^ 2)) = 0) :
    False := by
  have ha : L * X = 2 * n ^ 2 / 13 := by linear_combination (hc - 2 * hq - 5 * hr) / 26
  have hb : L ^ 2 = 27 * n ^ 2 / 728 := by
    linear_combination (22 * hq - hm + 27 * hr + 302 * ha) / 336
  have hd : X ^ 2 = -110 * n ^ 2 / 91 := by linear_combination -hq + 3 * hr - 16 * hb + 22 * ha
  apply pow_ne_zero 4 hn
  have he := congrArg (fun a : ℂ => a ^ 2) ha
  rw [mul_pow, hb, hd] at he
  linear_combination (-33124 / 2269) * he

theorem no_open (hn : n ≠ 0) (hx : X ^ 2 + n ^ 2 = 0) (d : ℚ) (hd : 1 < d)
    (he : D = L * d)
    (hq : -8 * D ^ 2 + 8 * (D * L) + (10 * (D * X) + (2 * (L * X) + (-1 * n ^ 2 + 2 * X ^ 2))) = 0)
    (hc : -16 * D ^ 2 + 16 * (D * L) + (33 * (D * X) + (4 * (L * X) + (-1 * n ^ 2 + 9 * X ^ 2))) = 0) :
    False := by
  have ha : 13 * D * X = 4 * n ^ 2 := by linear_combination hc - 2 * hq - 5 * hx
  have hb : 169 * D ^ 2 + 16 * n ^ 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination 169 * D ^ 2 * hx - (13 * D * X + 4 * n ^ 2) * ha
  have hf : (141 * (d : ℂ) - 24) * n ^ 2 = 0 := by
    linear_combination 169 * (d : ℂ) * hq + 8 * ((d : ℂ) - 1) * hb -
      (130 * (d : ℂ) + 26) * ha - 338 * (d : ℂ) * hx + (1352 * D + 338 * X) * he
  have hi : 141 * d - 24 = 0 := by exact_mod_cast (mul_eq_zero.mp hf).resolve_right (pow_ne_zero _ hn)
  linarith

end QS.PressurePlace.Face
