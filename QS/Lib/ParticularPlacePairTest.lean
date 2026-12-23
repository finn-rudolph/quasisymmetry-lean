module

public import QS.Lib.ParticularPlacePair

/-! Bilinear Q and C tests at a zero of k. The variables in slots
4 and 5 are the orders of the two signed components over ord k. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Rows

def bothModel (i : ℕ) : Formula :=
  let X := mul (x 19) (x 2)
  let a := mul (c 2) X
  let b := mul (c (-1)) (mul X (x 4))
  let d := mul (c (-1)) (mul X (x 5))
  if i < 2 then c 1 else if i = 4 then X
  else if 5 ≤ i ∧ i < 12 then jetF a b (c 1) (i - 5)
  else if 12 ≤ i ∧ i < 19 then jetF a d (c 1) (i - 12)
  else x i

def bothQ :=
  let a := x 4
  let d := add a (x 5)
  let p := add (add (power d 2) (mul (c (-1)) d)) (add (mul (c (-1)) a) (c (-2)))
  mul (mul (c (-16)) (power (x 2) 2)) p

def bothC :=
  let a := x 4
  let d := add a (x 5)
  let p := add (mul (c 6) (power a 2)) (mul (c 6) (mul a (power d 2)))
  let q := add (mul (c (-57)) (mul a d)) (mul (c 137) a)
  let r := add (mul (c (-3)) (power d 3)) (mul (c 40) (power d 2))
  let s := add (mul (c (-193)) d) (c 250)
  mul (mul (c (-16)) (power (x 2) 3)) (add (add p q) (add r s))

theorem both_q : bothCheck rowQ = true := by decide +kernel
theorem both_q_bound : pairGood firstJet lastJet bothJet 8 (both rowQ) = true := by decide +kernel
theorem both_q_test : checked bothModel (bothTop 8 rowQ) bothQ = true := by decide +kernel

theorem both_c : bothCheck rowC = true := by decide +kernel
theorem both_c_bound : pairGood firstJet lastJet bothJet 10 (both rowC) = true := by decide +kernel
theorem both_c_test : checked bothModel (bothTop 10 rowC) bothC = true := by decide +kernel

end QS.PressurePlace.Face
