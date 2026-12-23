module

public import QS.Lib.ActiveClockFieldWeight
public import QS.Lib.CertUnit
public import QS.Data.RowLiftJetQ2
public import QS.Data.RowLiftJetC32
public import QS.Data.RowLiftJetQ3
import Mathlib.Tactic.LinearCombination

/-! The three highest weighted forms from the checked P4 polynomials. -/

@[expose] public section

namespace QS.ActiveClock

open Cert RowLift

noncomputable section

/-- Ring expressions for the small homogeneous parts only. -/
inductive Form where
  | num : ℤ → Form
  | v : ℕ → Form
  | plus : Form → Form → Form
  | times : Form → Form → Form

namespace Form

def code : Form → CPoly
  | num n => [(n, 0)]
  | v i => [(1, 256 ^ i)]
  | plus a b => addP a.code b.code
  | times a b => mulP a.code b.code

def ok : Form → Bool
  | num _ | v _ => true
  | plus a b => a.ok && b.ok
  | times a b => a.ok && b.ok && noCarry (orAll a.code) (orAll b.code)

variable {K : Type*} [CommRing K]

def val (y : ℕ → K) : Form → K
  | num n => n
  | v i => y i
  | plus a b => a.val y + b.val y
  | times a b => a.val y * b.val y

theorem eval_code (y : ℕ → K) (f : Form) (h : f.ok = true) : eval y f.code = f.val y := by
  induction f with
  | num n => simp [code, val, mono_zero]
  | v i => simp [code, val, mono_unit]
  | plus a b ha hb =>
    simp only [ok, Bool.and_eq_true] at h
    rw [code, eval_addP, ha h.1, hb h.2, val]
  | times a b ha hb =>
    simp only [ok, Bool.and_eq_true] at h
    rw [code, eval_mulP _ _ _ h.2, ha h.1.1, hb h.1.2, val]

def sum : List Form → Form
  | [] => num 0
  | [a] => a
  | a :: b :: l => plus a (sum (b :: l))

def prod : List Form → Form
  | [] => num 1
  | [a] => a
  | a :: b :: l => times a (prod (b :: l))

def sq (a : Form) := times a a
def cube (a : Form) := times (sq a) a

/-- Weight six in the scaled Q₂. -/
def second : Form :=
  sum [prod [num (-4), v 4, v 5, sq (v 12)], prod [num (-12), sq (v 1), v 2, cube (v 12)],
    prod [num 2, v 5, v 19]]

/-- Weight nine in the scaled C₃₂. -/
def column : Form := times (num (-12)) (v 22)

/-- Weight ten in the scaled Q₃. Group the terms quadratic in Y and
the contribution of the first oscillator separately. -/
def third : Form :=
  let k := v 0
  let ki := v 1
  let ni := v 3
  let x := v 4
  let p := v 5
  let y := v 12
  let a := v 19
  sum [times (sq y) (sum [
    prod [num (-8), sq k, sq ni, sq (sq x), x, p],
    prod [ni, y, x, sum [times (num 120) (cube x), prod [num (-144), sq x, p],
      prod [num (-80), x, sq p], times (num (-64)) (cube p)]],
    prod [sq ki, sq y, sum [times (num 1380) (sq x), prod [num (-2600), x, p],
      times (num 1216) (sq p), prod [num 552, sq ki, v 2, y]]]]),
    times a (sum [prod [num 12, ni, x, p, y, plus x (times (num 2) p)],
      prod [num 12, sq ki, sq y, plus (times (num 3) x) (times (num 5) p)],
      prod [num 6, sq ki, a]]),
    prod [num 24, p, v 21]]

def check (n : ℕ) (p : CPoly) (f : Form) : Bool :=
  bounded n p && f.ok && isNil (addP (leading n p) (negP f.code)) &&
    Nat.beq (digit (orAll p) 23) 0 && Nat.beq (digit (orAll p) 24) 0

theorem check_second : check 6 jet_Q2_0 second = true := by decide +kernel
theorem check_column : check 9 jet_C32_0 column = true := by decide +kernel
theorem check_third : check 10 jet_Q3_0 third = true := by decide +kernel

theorem check_sound {n : ℕ} {p : CPoly} {f : Form} (h : check n p f = true) (y : ℕ → K) :
    bounded n p = true ∧ eval y (leading n p) = f.val y ∧
    digit (orAll p) 23 = 0 ∧ digit (orAll p) 24 = 0 := by
  simp only [check, Bool.and_eq_true] at h
  refine ⟨h.1.1.1.1, ?_, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2⟩
  have he := congrArg (eval y) (isNil_eq_true h.1.1.2)
  rw [eval_addP, eval_negP, eval_code y f h.1.1.1.2, eval_nil] at he
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

end Form

end

end QS.ActiveClock
