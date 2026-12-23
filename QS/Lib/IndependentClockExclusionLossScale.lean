module

public import QS.Lib.IndependentClockExclusionLoss
public import QS.Lib.ParticularPlaceSubstitute
import QS.Lib.RowLiftAltLaurent
import Mathlib.Tactic.Ring

/-! Scale the free jets and both polarizations at once. In the coefficient
environment, 0 is j, 2 and 3 are n and n⁻¹, 4 is X, 5 and 6 are U and ∂U,
and 12 through 18 are the scaled spin jets. Slots 19 and 20 now denote
A t⁻¹ and B t, while 21 and 22 denote the analogous second modes.
This change does not use a spin division or a choice of endpoint speed. -/

@[expose] public section

namespace QS.ClockExclusion.Harmonic

open Cert PressurePlace PressurePlace.Face Formula Edge

noncomputable section

def j := x 0
def n := x 2
def rate := prod [j,n]

def model : ℕ → Formula
  | 0 | 1 => .c 1
  | 4 => prod [rate,x 4]
  | 5 => prod [rate,x 5]
  | 6 => prod [power rate 2,x 6]
  | 7 => prod [power rate 3,x 7]
  | 8 => prod [power rate 4,x 8]
  | 9 => prod [power rate 5,x 9]
  | 10 => prod [power rate 6,x 10]
  | 11 => prod [power rate 7,x 11]
  | 13 => prod [rate,x 13]
  | 14 => prod [power rate 2,x 14]
  | 15 => prod [power rate 3,x 15]
  | 16 => prod [power rate 4,x 16]
  | 17 => prod [power rate 5,x 17]
  | 18 => prod [power rate 6,x 18]
  | 19 => prod [rate,sum [x 19,x 20]]
  | 20 => prod [n,sum [prod [.c (-1),x 19],x 20]]
  | 21 => prod [rate,n,sum [x 21,x 22]]
  | 22 => prod [power n 2,sum [prod [.c (-1),x 21],x 22]]
  | i => x i

/-- Cancel n with n⁻¹ and replace pairs of j factors by −1. -/
def cancel (m : ℕ) :=
  let b := min (digit m 2) (digit m 3)
  m-b*256^2-b*256^3

def reduce (e : ℤ × ℕ) : ℤ × ℕ :=
  let m := cancel e.2
  let a := digit m 0/2
  (e.1*(-1)^a,m-2*a)

def normal (p : CPoly) := p.foldr (fun e r => addP [reduce e] r) []

def matchesRow (p : CPoly) (f : Formula) :=
  let g := substitute model 39 p
  p.all (fun e => decide (e.2 < 256^39)) && g.safe && f.safe && decide (normal g.poly = f.poly)

variable {K : Type*} [CommRing K] (y : ℕ → K)

def inputs (i : ℕ) := (model i).val y

theorem cancel_val (hn : y 2*y 3 = 1) (m : ℕ) : mono y m = mono y (cancel m) := by
  let b := min (digit m 2) (digit m 3)
  obtain ⟨he,hg⟩ := RowLiftAlt.mono_sub_units y (j := 2) b m (min_le_left _ _)
  have he' := (RowLiftAlt.mono_sub_units y (j := 3) b (m-b*256^2)
    (by rw [hg 3 (by decide)]; exact min_le_right _ _)).1
  rw [he,he',mul_assoc,mul_comm (y 3^b),← mul_pow,hn,one_pow,mul_one]
  rfl

theorem normal_val (hj : y 0^2 = -1) (hn : y 2*y 3 = 1) (p : CPoly) :
    eval y (normal p) = eval y p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    let m := cancel e.2
    let a := digit m 0/2
    have he := (RowLiftAlt.mono_sub_units y (j := 0) (2*a) m (by unfold a;omega)).1
    rw [pow_mul,hj,pow_zero,mul_one] at he
    change eval y (addP [(e.1*(-1)^a,m-2*a)] (normal p)) = _
    rw [eval_addP,ih,eval_cons,eval_nil,add_zero,eval_cons,cancel_val y hn e.2,he]
    push_cast
    ring

theorem read (hj : y 0^2 = -1) (hn : y 2*y 3 = 1) {p : CPoly} {f : Formula}
    (h : matchesRow p f = true) : eval (inputs y) p = f.val y := by
  simp only [matchesRow,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold inputs
  rw [← val_substitute y model h.1.1.1,← Formula.eval_poly _ h.1.1.2,
    ← normal_val y hj hn,h.2,Formula.eval_poly _ h.1.2]

end
end QS.ClockExclusion.Harmonic
