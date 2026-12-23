module

public import QS.Lib.ParticularPlaceBoundValue
public import QS.Lib.ParticularPlaceN

/-! The combination 360 N + 12 x k² (12 M), retaining the fourth
power of k. V is p/(Jn), E is b₀₂−b₂₀−J b₁₁. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Rows Formula Cert

noncomputable section

def fixedMix (i : ℕ) : Formula :=
  match i with
  | 26 => x 26
  | 27 => add (add (x 25) (x 27)) (mul (x 19) (x 26))
  | _ => boundModel i

def mixMult := mul (c 12) (x 4)

def nMix := top fixedW flat 4 0 rowN ++
  mulP mixMult.poly (top fixedW flat 2 0 rowM)

def nQuot :=
  let jb := mul (x 19) (x 26)
  let ni := mul (x 2) (x 35)
  let linear := add (add (mul (c (-60)) (x 27)) (mul (c 12) evenTerm))
    (add (mul (c (-60)) jb) (add (mul (c 52) ni) (c (-26))))
  let fixed := add (add (mul (c 54) (x 27)) (mul (c (-3)) evenTerm))
    (add (mul (c 27) jb) (add (mul (c 8) ni) (c 40)))
  add (mul (x 5) linear) fixed

def nAnswer :=
  let rest := mul (atEV 2 (-2) 1) nQuot
  let main := mul (mul (c 8) (power (x 5) 2)) (add (mul (c 2) (x 5)) (c (-1)))
  mul (mul (c (-12)) (mul (x 19) (power (x 2) 3))) (add main rest)

theorem n_fixed : good fixedW flat 4 0 rowN = true := by decide +kernel

theorem n_carry :
    noCarry (orAll mixMult.poly) (orAll (top fixedW flat 2 0 rowM)) = true := by decide +kernel

theorem n_fixed_check : checked fixedMix nMix nAnswer = true := by decide +kernel

end

end QS.PressurePlace.Face
