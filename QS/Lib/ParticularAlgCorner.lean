module

public import QS.Lib.ParticularAlgTwo
public import QS.Lib.ParticularAlgBandM
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section


open Cert RowLift Weight Symbols Form Rows

def count : ℕ → ℕ
  | 4 | 6 | 13 | 16 => 1
  | 7 | 14 | 17 => 2
  | 8 | 15 | 18 => 3
  | _ => 0

namespace BandM

def corner : Form := (add (add (add
  (scale (-180) (mul (mul (mul (v 1) (v 1)) (mul (v 4) (v 4))) (mul (mul (v 4) (v 5)) (mul (v 6) (v 9))))) (add
  (scale (-180) (mul (mul (mul (v 1) (v 1)) (mul (v 4) (v 4))) (mul (mul (v 4) (v 5)) (mul (v 12) (v 16)))))
  (scale (-180) (mul (mul (v 1) (mul (v 1) (v 4))) (mul (mul (v 4) (v 5)) (mul (v 7) (v 9))))))) (add (add
  (scale (-180) (mul (mul (v 1) (mul (v 1) (v 4))) (mul (mul (v 4) (v 5)) (mul (v 12) (v 17)))))
  (scale (-144) (mul (mul (v 1) (mul (v 1) (v 4))) (mul (mul (v 4) (v 6)) (mul (v 6) (v 9)))))) (add
  (scale (-288) (mul (mul (v 1) (mul (v 1) (v 4))) (mul (mul (v 4) (v 6)) (mul (v 12) (v 16)))))
  (scale (72) (mul (mul (v 1) (mul (v 1) (v 4))) (mul (v 6) (mul (v 7) (v 9)))))))) (add (add
  (scale (72) (mul (mul (v 1) (mul (v 1) (v 4))) (mul (v 6) (mul (v 12) (v 17))))) (add
  (scale (72) (mul (mul (v 1) (mul (v 1) (v 4))) (mul (v 7) (mul (v 12) (v 16)))))
  (scale (48) (mul (mul (v 1) (v 1)) (mul (v 6) (mul (v 8) (v 9))))))) (add (add
  (scale (48) (mul (mul (v 1) (v 1)) (mul (v 6) (mul (v 12) (v 18)))))
  (scale (48) (mul (mul (v 1) (v 1)) (mul (v 7) (mul (v 7) (v 9)))))) (add
  (scale (96) (mul (mul (v 1) (v 1)) (mul (v 7) (mul (v 12) (v 17)))))
  (scale (48) (mul (mul (v 1) (v 1)) (mul (v 8) (mul (v 12) (v 16)))))))))

theorem lower_count : fits count 4 lower = true := by decide +kernel
theorem regrouped_count : fits count 4 regrouped.poly = true := by decide +kernel
theorem corner_check : corner.checks (top count 4 (top band 6 regrouped.poly)) = true := by
  decide +kernel

variable {k x p T Y : Germ} {V : ValuationSubring Germ} {a z w : ℕ → Germ}

theorem zero (v : Pole k x V) (hc : Near V.valuation p⁻¹ 0)
    (hu : Near V.valuation (p*x⁻¹) 0)
    (ha : ∀ i, Pair V p⁻¹ (p*x⁻¹) (band i) (count i) (a i) (z i))
    (hw : ∀ i, Pair V p⁻¹ (p*x⁻¹) (band i) (count i) (grouped a i) (w i))
    (he : eval a Mrow = 0) : Near V.valuation (value w corner) 0 := by
  have h₁ := (Pair.row v hc hu lower_fits lower_count ha).raise hc hu
    (by decide : 5 ≤ 6) (le_refl 4) (.inl (by decide))
  have h₂ := Pair.row v hc hu regrouped_fits regrouped_count hw
  rw [lower,eval_addP,eval_mulP _ _ _ mul_ok,he,mul_zero,zero_add,eval_negP,
    sound _ _ lifted_ok,lifted,plug_eval] at h₁
  rw [sound _ _ regrouped_ok,checked _ corner_check] at h₂
  have h := h₁.add h₂
  rw [show (fun i => value a (relabel i)) = grouped a from rfl, Pair,zero_add,neg_add_cancel,zero_mul] at h
  exact h.symm

theorem formula (h1 : w 1 = k⁻¹) (h4 : w 4 = 1) (h5 : w 5 = 1)
    (h6 : w 6 = Y) (h7 : w 7 = -(Y*(Y+1))) (h8 : w 8 = 3*Y^2*(Y+1))
    (h9 : w 9 = Tilt.norm p T) (h16 : w 16 = 0) (h17 : w 17 = 0) (h18 : w 18 = 0) :
    value w corner = 12*k⁻¹^2*Tilt.norm p T*Y^2*(1+14*Y+16*Y^2) := by
  simp only [corner,value,scale,h1,h4,h5,h6,h7,h8,h9,h16,h17,h18,mul_zero]
  ring

end BandM

end

end QS.ParticularAlg.Signed
