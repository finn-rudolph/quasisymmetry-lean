module

public import QS.Lib.ParticularPlaceHighEnd
public import QS.Lib.ParticularPlaceNSign
public import QS.Lib.ParticularPlaceNError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! The N projection for a putative quadratic tilt pole. The remainder has k-degree at most three
and finite degree at most four. It is therefore negligible at order twelve. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Cert Rows

def quadSigned := weight 1 2 0
def quadOrd := weight 1 2 2
def rawK := weight 1 0 0

def doubleVal :=
  let a := mul (c 2) (x 4)
  unitK (nominal a (mul (c 3) (x 4)) (x 12) a zeroF)

def doubleN :=
  let yz := mul (x 4) (x 12)
  let b := add (mul (c (-1505)) highParam) (add (mul (c 223416) yz) (c (-5804)))
  mul (mul (c (-96)) (power (x 4) 5)) b

theorem quad_bound : good quadSigned flat 12 0 (signPoly nHigh) = true := by decide +kernel
theorem quad_rest : good quadOrd flat 11 0 nLow = true := by decide +kernel
theorem quad_test : checked doubleVal (top quadSigned flat 12 0 (signPoly nHigh)) doubleN = true := by
  decide +kernel

theorem quad_sum (m : ℕ) : deg quadOrd m = deg rawK m + 2 * deg finiteW m := by
  have he (i : ℕ) (hi : i < 19) : quadOrd i = rawK i + 2 * finiteW i := by
    interval_cases i <;> rfl
  have hd (i : ℕ) (hi : i ≤ 19) :
      degN quadOrd m i = degN rawK m i + 2 * degN finiteW m i := by
    induction i with
    | zero => simp [degN]
    | succ i ih =>
      simp only [degN, ih (by omega), he i (by omega)]
      ring
  exact hd 19 le_rfl

theorem quad_error {p : CPoly} (he : good finiteW flat 4 0 p = true)
    (hk : good (weight 1 0 0) (weight 1 0 1) 3 3 p = true) :
    good quadOrd flat 11 0 p = true := by
  simp only [good, List.all_eq_true, decide_eq_true_eq] at he hk ⊢
  intro e h
  have ht := he e h
  have hn := (hk e h).1
  change deg rawK e.2 ≤ 3 at hn
  rw [quad_sum]
  exact ⟨by omega, ht.2⟩

end QS.PressurePlace.Face
