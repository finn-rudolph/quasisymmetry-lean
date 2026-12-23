module

public import QS.Proofs.PlaceSpinLiftModel
public import QS.Lib.ParticularPlaceSubline
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Small coefficient identities. Reduce each difference modulo n·ni = 1
and the indicated squared amplitudes, clearing only integer constants.
The reduction depth bounds the number of rewrites, not the degree of the
identity for which the checker is sound. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open Formula Cert Face Rows PressureInput

noncomputable section

def lowerSq (i : ℕ) (b : ℤ) : ℕ → (ℤ × ℕ) → ℤ × ℕ
  | 0, e => e
  | n+1, e => if 2 ≤ digit e.2 i then lowerSq i b n (-e.1,e.2-2*256^i)
    else (e.1 * b ^ (n+1), e.2)

theorem lowerSq_ok (a : ℕ → ℂ) {i : ℕ} {b : ℤ} (hb : b * a i ^ 2 = -1)
    (n : ℕ) (e : ℤ × ℕ) :
    eval a [lowerSq i b n e] = (b : ℂ)^n * eval a [e] := by
  induction n generalizing e with
  | zero => simp [lowerSq]
  | succ n ih =>
    rw [lowerSq]
    split
    · rename_i he
      rw [ih,pow_succ]
      simp only [eval_cons,eval_nil,add_zero,Int.cast_neg]
      rw [(RowLiftAlt.mono_sub_units a (j := i) 2 e.2 he).1]
      linear_combination -(b : ℂ)^n * e.1 * mono a (e.2-2*256^i) * hb
    · simp [eval_cons]; ring

def norm (b : ℤ) (g : Bool) (p : CPoly) :=
  sumAll (p.map fun t =>
    let e := lowerSq 19 b 6 (t.1, cancelCode 2 3 t.2)
    [if g then lowerSq 18 2 3 e else e])

theorem norm_ok (a : ℕ → ℂ) {b : ℤ} {g : Bool}
    (hn : a 2*a 3 = 1) (hb : b*a 19^2 = -1) (hg : g = true → 2*a 18^2 = -1) (p : CPoly) :
    eval a (norm b g p) = (if g then 8 else 1) * (b : ℂ)^6 * eval a p := by
  rw [norm, eval_sumAll]
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [List.map_cons, sumEval_cons, ih, eval_cons _ e p, mul_add]
    congr 1
    dsimp only
    cases g
    · rw [ite_eq_right (by decide),lowerSq_ok a hb]
      simp [cancel_complex a (by decide) hn]
    · have h2 : ((2 : ℤ) : ℂ)*a 18^2 = -1 := by simpa using hg rfl
      rw [ite_eq_left rfl,lowerSq_ok a h2,lowerSq_ok a hb]
      simp [cancel_complex a (by decide) hn]
      ring

def test (b : ℤ) (g : Bool) (e : Formula) : Bool :=
  e.safe && isNil (norm b g e.poly)

theorem test_ok {b : ℤ} {g : Bool} {e : Formula} (he : test b g e = true)
    (a : ℕ → ℂ) (hn : a 2*a 3 = 1) (hb : b*a 19^2 = -1)
    (hg : g = true → 2*a 18^2 = -1) : e.val a = 0 := by
  simp only [test,Bool.and_eq_true] at he
  have hh := norm_ok a hn hb hg e.poly
  rw [isNil_eq_true he.2,eval_nil,eval_poly a he.1] at hh
  have hb' : (b : ℂ) ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  exact (mul_eq_zero.mp hh.symm).resolve_left (by split <;> simp [hb'])

def subF (x y : Formula) := add x (mul (c (-1)) y)
def sc (n : ℤ) (x : Formula) := mul (c n) x
def sqF (x : Formula) := mul x x

theorem val_subF (a : ℕ → ℂ) (x y : Formula) :
    (subF x y).val a = x.val a - y.val a := by simp [subF,Formula.val,sub_eq_add_neg]
theorem val_sc (a : ℕ → ℂ) (n : ℤ) (x : Formula) :
    (sc n x).val a = n * x.val a := rfl
theorem val_sqF (a : ℕ → ℂ) (x : Formula) :
    (sqF x).val a = x.val a ^ 2 := by rw [sq]; rfl

end
end QS.PressurePlace.LiftJet
