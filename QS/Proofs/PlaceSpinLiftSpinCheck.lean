module

public import QS.Proofs.PlaceSpinLiftCheck
public import QS.Proofs.PlaceSpinLiftFirst
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Division-free first-variation tests at spin poles. Slot 17 is 1/48,
slot 18 is the nonzero spin amplitude t, and slot 19 is the sign j.
When g = 0 below the amplitude square is left unrestricted, otherwise
g t² = −1. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows PressureInput

noncomputable section

def clear : ℕ → (ℤ × ℕ) → ℤ × ℕ
  | 0, e => e
  | n+1, e => if 1 ≤ digit e.2 17 then clear n (e.1,e.2-256^17)
    else (e.1 * 48 ^ (n+1), e.2)

theorem clear_ok (a : ℕ → ℂ) (hb : 48*a 17 = 1) (n : ℕ) (e : ℤ × ℕ) :
    eval a [clear n e] = (48 : ℂ)^n * eval a [e] := by
  induction n generalizing e with
  | zero => simp [clear]
  | succ n ih =>
    rw [clear]
    split
    · rename_i he
      rw [ih,pow_succ]
      simp only [eval_cons,eval_nil,add_zero]
      rw [(RowLiftAlt.mono_sub_units a (j := 17) 1 e.2 he).1,one_mul,pow_one]
      linear_combination -(48 : ℂ)^n * e.1 * mono a (e.2-256^17) * hb
    · simp [eval_cons]; ring

def normal (g : ℤ) (p : CPoly) :=
  sumAll (p.map fun t =>
    let e := clear 12 (lower 12 (t.1, cancelCode 2 3 t.2))
    [if g = 0 then e else lowerSq 18 g 8 e])

structure Legal (a : ℕ → ℂ) (g : ℤ) : Prop where
  hn : a 2*a 3 = 1
  hb : 48*a 17 = 1
  hj : a 19^2 = -1
  hg : g ≠ 0 → g*a 18^2 = -1

theorem normal_ok {a : ℕ → ℂ} {g : ℤ} (l : Legal a g) (p : CPoly) :
    eval a (normal g p) = (if g = 0 then 1 else (g : ℂ)^8) * (48 : ℂ)^12 * eval a p := by
  rw [normal,eval_sumAll]
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [List.map_cons, sumEval_cons, ih, eval_cons _ e p, mul_add]
    congr 1
    dsimp only
    split
    · rw [clear_ok a l.hb,lower_eval a l.hj]
      simp [cancel_complex a (by decide) l.hn]
    · rename_i h
      rw [lowerSq_ok a (l.hg h),clear_ok a l.hb,lower_eval a l.hj]
      simp [cancel_complex a (by decide) l.hn,mul_assoc]

def check (g : ℤ) (e : Formula) : Bool := e.safe && isNil (normal g e.poly)

theorem Legal.ok {a : ℕ → ℂ} {g : ℤ} (l : Legal a g) {e : Formula}
    (he : check g e = true) : e.val a = 0 := by
  simp only [check,Bool.and_eq_true] at he
  have hh := normal_ok l e.poly
  rw [isNil_eq_true he.2,eval_nil,eval_poly a he.1] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by split <;> simp_all)

end
end QS.PressurePlace.LiftJet.Spin
