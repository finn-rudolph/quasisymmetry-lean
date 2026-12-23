module

public import QS.Proofs.PlaceSpinLiftSpinIdentity
public import QS.Data.PlaceSpinLift
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The spin test at r = −7/16. Slot 8 carries X₁ = 32/25. `QS.Data.PlaceSpinLift` supplies the
band. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows PressureInput

noncomputable section

def clearX : ℕ → (ℤ × ℕ) → ℤ × ℕ
  | 0, e => e
  | n+1, e => if 1 ≤ digit e.2 8 then clearX n (32*e.1,e.2-256^8)
    else (e.1 * 25 ^ (n+1), e.2)

theorem clearX_ok (a : ℕ → ℂ) (hx : 25*a 8 = 32) (n : ℕ) (e : ℤ × ℕ) :
    eval a [clearX n e] = (25 : ℂ)^n * eval a [e] := by
  induction n generalizing e with
  | zero => simp [clearX]
  | succ n ih =>
    rw [clearX]
    split
    · rename_i he
      rw [ih,pow_succ]
      simp only [eval_cons,eval_nil,add_zero,Int.cast_mul,Int.cast_ofNat]
      rw [(RowLiftAlt.mono_sub_units a (j := 8) 1 e.2 he).1,one_mul,pow_one]
      linear_combination -(25 : ℂ)^n * e.1 * mono a (e.2-256^8) * hx
    · simp [eval_cons]; ring

def checkX (e : Formula) : Bool :=
  e.safe && isNil (sumAll ((normal (-32) e.poly).map fun t => [clearX 1 t]))

theorem Legal.seven_ok {a : ℕ → ℂ} (l : Legal a (-32)) (hx : 25*a 8 = 32)
    {e : Formula} (he : checkX e = true) : e.val a = 0 := by
  have hh (p : CPoly) :
      eval a (sumAll (p.map fun t => [clearX 1 t])) = 25 * eval a p := by
    rw [eval_sumAll]
    induction p with
    | nil => simp
    | cons t p ih =>
      rw [List.map_cons,sumEval_cons,ih,clearX_ok a hx,pow_one,
        eval_cons _ t p,mul_add,eval_cons,eval_nil,add_zero]
  simp only [checkX,Bool.and_eq_true] at he
  have h := hh (normal (-32) e.poly)
  rw [isNil_eq_true he.2,eval_nil,normal_ok l,eval_poly a he.1,← mul_assoc] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

def seven := side Proj.first Case.seven.r (scale (x 8)) (scale (x 10)) (scale (x 11))
  (params Case.seven.r)

def sevenQ :=
  add (add (c (1403021*25)) (sc (25863*3200) W))
    (add (sc (-14123*1600) (d Case.seven.r)) (sc (-30479*3200) JB))

def sevenM := subF (c (244*32768)) (sc (24*819200) (x 10))

def sevenD := seven.row 4 Drop.band

theorem band_degree : Spec.goodRow (weight 1 0 1) 4 Drop.band = true := by decide +kernel

/-- After division by 819200 n²t, the obstruction is
155925/4096 = 60 · 10395/16384. No reality assumptions. -/
theorem seven_test : checkX
    (subF (add (add (sc 819200 sevenD) (mul sevenQ (Q₁ seven)))
      (add (add (sc (3607*12800) (C₁ seven)) (sc (55*12800) (M₁ seven)))
        (add (sc (-409600) (N₁ seven)) (mul sevenM (M₀ seven)))))
      (sc (155925*200) (mul (sqF (x 2)) (x 18)))) = true := by
  decide +kernel

end
end QS.PressurePlace.LiftJet.Spin
