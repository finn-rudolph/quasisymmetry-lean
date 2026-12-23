module

public import QS.Lib.ActiveClockFieldCorrectionSound
import Mathlib.Tactic.Ring

/-! The two numerators and the leading value of L in the radial chart. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Packed Cert RowLift

variable {R : Type*} [CommRing R] {x : ℕ → R}

def lNum (x : ℕ → R) (j : R) :=
  -12*(x 0 ^ 2 * x 43)*(x 5+j*x 12) - j*(x 2*x 1 ^ 2) + x 4 + 4*x 5

def sNum (x : ℕ → R) (j : R) :=
  24*(x 0 ^ 2 * x 43)*j*(x 5+j*x 12) - 4*x 12 - 4*j*x 5 - 2*j*x 4 - 2*(x 2*x 1 ^ 2)

def wNum (x : ℕ → R) (j : R) :=
  -264*(x 0 ^ 2 * x 43)*j*(x 5+j*x 12) - 80*x 12 + 24*j*x 5 + 164*j*x 4 +
    204*(x 2*x 1 ^ 2) - 48*x 35

def factor (x : ℕ → R) := 48 * (x 1 ^ 2 * (x 5 ^ 2 + x 12 ^ 2))

theorem kZ_value (x : ℕ → R) : Gives x kZ (x 0 ^ 2 * x 43) :=
  (var x 0).square.mul (var x 43)

theorem L₂_value (x : ℕ → R) : Gives x L₂ (lNum x (x 49)) := by
  have h₁ := ((num x (-12)).mul ((kZ_value x).mul (U_value x))).add
    ((var x 49).mul (N_value x)).neg
  convert h₁.add ((var x 4).add ((num x 4).mul (var x 5))) using 1
  · rfl
  unfold lNum
  push_cast
  ring

theorem S₄_value (x : ℕ → R) : Gives x S₄ (sNum x (x 49)) := by
  have h₁ := (num x 24).mul ((kZ_value x).mul ((var x 49).mul (U_value x)))
  have h₂ := ((num x (-2)).mul ((var x 49).mul (var x 4))).add ((num x (-2)).mul (N_value x))
  have h₃ := ((num x (-4)).mul ((var x 49).mul (var x 5))).add h₂
  convert h₁.add (((num x (-4)).mul (var x 12)).add h₃) using 1
  · rfl
  unfold sNum
  push_cast
  ring

theorem W₁₂₈_value (x : ℕ → R) : Gives x W₁₂₈ (wNum x (x 49)) := by
  have h₁ := (num x (-264)).mul ((kZ_value x).mul ((var x 49).mul (U_value x)))
  have h₂ := ((num x 204).mul (N_value x)).add ((num x (-48)).mul (var x 35))
  have h₃ := ((num x 164).mul ((var x 49).mul (var x 4))).add h₂
  have h₄ := ((num x 24).mul ((var x 49).mul (var x 5))).add h₃
  convert h₁.add (((num x (-80)).mul (var x 12)).add h₄) using 1
  · rfl
  unfold wNum
  push_cast
  ring

theorem sErr_value (x : ℕ → R) : Gives x sErr (4 * x 52 - sNum x (x 49)) := by
  simpa only [sub_eq_add_neg, Int.cast_ofNat] using!
    ((num x 4).mul (var x 52)).add (S₄_value x).neg

theorem wErr_value (x : ℕ → R) : Gives x wErr (128 * x 51 - wNum x (x 49)) := by
  simpa only [sub_eq_add_neg, Int.cast_ofNat] using!
    ((num x 128).mul (var x 51)).add (W₁₂₈_value x).neg

theorem mTarget_value (x : ℕ → R) :
    Gives x mTarget (x 50 * (factor x * (x 49 * (4 * x 52 - sNum x (x 49))))) :=
  (var x 50).mul ((F_value x).mul ((var x 49).mul (sErr_value x)))

theorem vTarget_value (x : ℕ → R) :
    Gives x vTarget (x 50 * (factor x *
      (val x slopeS * (4 * x 52 - sNum x (x 49)) +
        -2 * (x 49 * ((x 5+x 49*x 12) * (128 * x 51 - wNum x (x 49))))))) := by
  have hs : Gives x slopeS (val x slopeS) := fun _ => rfl
  have hw := (num x (-2)).mul ((var x 49).mul ((U_value x).mul (wErr_value x)))
  simpa only [Int.cast_neg, Int.cast_ofNat] using!
    (var x 50).mul ((F_value x).mul ((hs.mul (sErr_value x)).add hw))

end QS.ActiveClock.Polar
