module

public import QS.Lib.ParticularPlaceSpeedAbove
public import QS.Lib.ParticularPlaceExtra
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Replace x with s + Jn/k² after the signed change on the spin jets.
Slot 4 stores s in the new polynomial. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Formula Rows
open scoped LaurentSeries WithZero

noncomputable section

def moveVar (i : ℕ) : Formula :=
  if i = 4 then add (x 4) (mul (mul (x 19) (x 2)) (power (x 1) 2)) else x i

def moveCheck (p : CPoly) : Bool :=
  p.all (fun e => decide (e.2 < 256 ^ 39)) && (substitute moveVar 39 p).safe

def move (p : CPoly) :=
  sumAll ((substitute moveVar 39 p).poly.map fun t => [lower 8 t])

def moveQ := move (signPoly rowQ)
def moveC := move (signPoly rowC)

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k} {J : ℂ}
    {u : ℕ → ℂ}

def corrected (h : Curve F k) (x p Y : F) (u : ℕ → ℂ) (J : ℂ) :=
  putSign (algebraMap ℂ F J) (jet h (x - algebraMap ℂ F (J * u 2) / k ^ 2)
    p (p - algebraMap ℂ F J * Y) u)

theorem move_jet :
    (fun i => (moveVar i).val (corrected h x p Y u J)) =
      putSign (algebraMap ℂ F J) (jet h x p (p - algebraMap ℂ F J * Y) u) := by
  funext i
  match i with
  | 4 =>
    norm_num [moveVar, val, val_power, corrected, jet, putSign, map_mul, div_eq_mul_inv]
  | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | _ + 25 => rfl

theorem move_zero {P : CPoly} (hs : checkSign P = true) (hc : moveCheck (signPoly P) = true)
    (hj : J ^ 2 = -1) (hz : eval (jet h x p Y u) P = 0) :
    eval (corrected h x p Y u J) (move (signPoly P)) = 0 := by
  rw [moveCheck, Bool.and_eq_true] at hc
  rw [move, lower_sum _ (by simp only [corrected, putSign, ↓reduceIte, ← map_pow, hj, map_neg, map_one]),
    eval_poly _ hc.2, val_substitute _ _ hc.1, move_jet]
  exact signed_zero hs hj hz

def smallW (y : ℤ) (i : ℕ) := if i = 4 then 0 else weight (-1) 2 y i
def fallW (i : ℕ) := if i = 4 then 0 else superW i
def normW := weight 0 0 (-1)

theorem mv_q : moveCheck (signPoly rowQ) = true := by decide +kernel
theorem mv_c : moveCheck (signPoly rowC) = true := by decide +kernel

end

end QS.PressurePlace.Face
