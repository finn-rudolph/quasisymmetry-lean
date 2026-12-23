module

public import QS.Lib.ParticularPlaceQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Face

open Formula Cert Rows

theorem no_quad {u : ℕ → ℂ} {J V Z : ℂ} (hj : J ^ 2 = -1) (hn : u 2 * u 3 = 1)
    (hv : V ≠ 0)
    (hq : eval (putSign J (amplitudes u 1 2 3 Z 2 0)) (top highR highD 6 2 (signPoly rowQ)) = 0)
    (hc : eval (putSign J (amplitudes u 1 2 3 Z 2 0)) (top highR highD 8 3 (signPoly rowC)) = 0)
    (hm : eval (putSign J (amplitudes u 1 (2 * V) (3 * V) (Z / V) (2 * V) 0))
      (top quadSigned flat 12 0 (signPoly nHigh)) = 0) : False := by
  have eq := checked_ok high_checkQ (args u 1 J 2 0 Z) (by simp [args]) hn hj
  have ec := checked_ok high_checkC (args u 1 J 2 0 Z) (by simp [args]) hn hj
  have em := checked_ok quad_test (args u 1 J V 0 (Z / V)) (by simp [args]) hn hj
  have hd : (highOffset 2).val (args u 1 J 2 0 Z) = 0 := by norm_num [highOffset, val, args]
  rw [high_match hd, show (2 : ℂ) + 1 = 3 by norm_num, hq, highEndQ, val] at eq
  rw [high_match hd, show (2 : ℂ) + 1 = 3 by norm_num, hc, highEndC, val] at ec
  unfold doubleVal at em
  rw [unitK_val, nom_val (x := 2 * V) (p := 3 * V) (t := Z / V) (μ := 2 * V) (ν := 0)
    (by norm_num [args, val]) (by norm_num [args, val]) rfl (by norm_num [args, val])
    (by norm_num [zeroF, val]), hm, doubleN, val] at em
  have e := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num [val, args])
  have f := (mul_eq_zero.mp ec.symm).resolve_left (by norm_num [val, args, sign_ne hj])
  have g := (mul_eq_zero.mp em.symm).resolve_left (by norm_num [val, args, power, hv])
  norm_num only [val, args, highParam, tri, val_power] at e f g
  rw [mul_div_cancel₀ _ hv] at g
  have hz : Z = 5 / 96 := by linear_combination (f - 6 * e) / 1152
  have hh : (17496 : ℂ) = 0 := by linear_combination g + (1505 / 2) * e - 331776 * hz
  norm_num at hh

end QS.PressurePlace.Face
