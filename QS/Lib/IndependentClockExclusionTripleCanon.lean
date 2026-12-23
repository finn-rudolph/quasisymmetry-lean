module

public import QS.Lib.IndependentClockExclusionTripleModel
import QS.Lib.RowLiftAltLaurent
import Mathlib.Tactic.LinearCombination

/-! Compare the packed coefficients modulo the two inverse pairs
using the existing Laurent identity theorem of the row library. -/

@[expose] public section

namespace QS.ClockExclusion.Triple

open ActiveClock Cert Packed MomentField RowLiftAlt

noncomputable section

variable {y : ℕ → Ser} {p : Packed} {q : Form} {a : Ser}

structure Units (y : ℕ → Ser) : Prop where
  κ : y 0 * y 1 = 1
  n : y 2 * y 3 = 1

def clean (p : CPoly) := p.filter fun e => decide (e.1 ≠ 0)

theorem clean_val (y : ℕ → Ser) (p : CPoly) : eval y (clean p) = eval y p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    by_cases h : e.1 = 0 <;> simp [clean,h,eval_cons] at ih ⊢ <;> rw [ih]

def identity (p : Packed) (q : Form) := p.ok && q.ok &&
  checkLaurent 0 1 2 3 8 8 [((0,0),[(1,0)],clean p.terms),((0,0),[(-1,0)],q.code)]

theorem Units.eq (h : Units y) (hp : Gives y p a) (he : identity p q = true) :
    a = q.val y := by
  simp only [identity,Bool.and_eq_true] at he
  have ht := checkLaurent_sound y (by decide : 0 ≠ 1) (by decide : 2 ≠ 3)
    (by decide : 2 ≠ 0) (by decide : 2 ≠ 1) h.κ h.n _ he.2
  have hv : eval y p.terms = a := hp he.1.1
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,clean_val,
    hv,Form.eval_code _ q he.1.2,eval_cons,mono_zero,eval_nil,Int.cast_one,Int.cast_neg,
    mul_one,add_zero,one_mul] at ht
  linear_combination ht

end
end QS.ClockExclusion.Triple
