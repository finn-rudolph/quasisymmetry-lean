module

public import QS.Lib.ParticularPlaceSpeedValue
public import QS.Lib.ParticularPlaceSpeedSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace QS.PressurePlace.Face

open Cert Formula

theorem last_false {u : ℕ → ℂ} {J : ℂ} (hn : u 2 * u 3 = 1) (hj : J ^ 2 = -1)
    {d : ℚ} (hd : 0 < d)
    (hc : eval (amplitudes u 2 0 J 1 J (J * d)) (top lastW lastV 4 1 rowC) = 0) :
    False := by
  have he := checked_ok last_c_check (args u 2 J d 0 1) (by norm_num [args]) hn hj
  have ha : (fun i => (lastModel i).val (args u 2 J d 0 1)) = amplitudes u 2 0 J 1 J (J * d) := by
    funext i
    match i with
    | 1 | 2 | 3 | 5 | 20 | 21 | 22 | 23 | 24 | _ + 25 => rfl
    | 0 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 =>
      norm_num [lastModel, nominal, jetF_val, val, zeroF, args, amplitudes]
  rw [ha, hc] at he
  have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : d + 2 ≠ 0)
  have h3 : (d : ℂ) + 3 ≠ 0 := by exact_mod_cast (by linarith : d + 3 ≠ 0)
  norm_num [lastC, val, args, h1, h2, h3] at he

end QS.PressurePlace.Face
