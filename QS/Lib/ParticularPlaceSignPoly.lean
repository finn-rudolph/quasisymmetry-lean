module

public import QS.Lib.ParticularPlaceSubstitute
import QS.Lib.CertSum
import QS.Lib.CertUnit
import Mathlib.Tactic.Ring

/-! Signed coordinate change on checked jet polynomials. After setting
the six particular modes to zero, use slot 19 for the sign J.
The input at position 12+j now denotes D^j(p-JY), so the corresponding
spin input of the original equation is J times the difference. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Formula

noncomputable section

def signedVar (i : ℕ) : Formula :=
  if i < 12 then x i else if i < 19 then mul (x 19) (add (x i) (mul (c (-1)) (x (i-7))))
  else if i < 25 then zeroF else x i

def checkSign (p : CPoly) : Bool :=
  p.all (fun e => decide (e.2 < 256 ^ 39)) && (substitute signedVar 39 p).safe

def dropPair (m : ℕ) := m - 2 * 256 ^ 19

def lower : ℕ → (ℤ × ℕ) → ℤ × ℕ
  | 0, t => t
  | n + 1, t => if 2 ≤ digit t.2 19 then lower n (-t.1, dropPair t.2) else t

def signPoly (p : CPoly) : CPoly :=
  sumAll ((substitute signedVar 39 p).poly.map fun t => [lower 8 t])

variable {R : Type*} [Field R]

theorem drop_mono (x : ℕ → R) (hj : x 19 ^ 2 = -1)
    (m : ℕ) (h : 2 ≤ digit m 19) : mono x m = -mono x (dropPair m) := by
  have he : 2 ≤ m / 256 ^ 19 := h.trans (Nat.mod_le _ _)
  have hi : 2 * 256 ^ 19 ≤ m := (Nat.le_div_iff_mul_le (by decide)).mp he
  have hd : digit (dropPair m) 19 < 254 := by
    unfold dropPair digit
    rw [Nat.mul_comm 2, Nat.sub_mul_div]
    unfold digit at h
    omega
  have hd' : digit (dropPair m + 256 ^ 19) 19 < 255 := by
    rw [digit_add_unit]
    omega
  calc
    _ = mono x (dropPair m + 256 ^ 19 + 256 ^ 19) := by
      congr 1
      unfold dropPair
      omega
    _ = _ := by rw [mono_add_unit _ _ _ hd', mono_add_unit _ _ _ (by omega), mul_assoc, ← sq,
      hj, mul_neg_one]

theorem lower_eval (x : ℕ → R) (hj : x 19 ^ 2 = -1) (n : ℕ) (t : ℤ × ℕ) :
    eval x [lower n t] = eval x [t] := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [lower]
    split
    · rename_i h
      rw [ih, eval_cons, eval_cons, drop_mono x hj t.2 h]
      simp
    · rfl

theorem lower_sum (x : ℕ → R) (hj : x 19 ^ 2 = -1) (p : CPoly) :
    eval x (sumAll (p.map fun t => [lower 8 t])) = eval x p := by
  rw [eval_sumAll]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, sumEval_cons, lower_eval x hj, ih]
    simp

theorem signPoly_eval {p : CPoly} (hc : checkSign p = true) (x : ℕ → R) (hj : x 19 ^ 2 = -1) :
    eval x (signPoly p) = eval (fun i => (signedVar i).val x) p := by
  rw [checkSign, Bool.and_eq_true] at hc
  rw [signPoly, lower_sum x hj, Formula.eval_poly _ hc.2, val_substitute x _ hc.1]

end

end QS.PressurePlace.Face
