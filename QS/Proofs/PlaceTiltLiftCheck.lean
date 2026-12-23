module

public import QS.Proofs.PlaceSpinLiftCheck
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Clearing the fixed rational coefficients and the two amplitude squares
in the tilted charts. A rule allows any fixed number of rewrites. The
identity checked below is valid even if the resulting form is not reduced. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line

open Formula Cert Face PressureInput

structure Rule where
  i : ℕ
  d : ℕ
  a : ℤ
  b : ℤ
  depth : ℕ

namespace Rule

noncomputable section

def Good (u : ℕ → ℂ) (r : Rule) : Prop :=
  (r.b : ℂ) * u r.i ^ r.d = r.a ∧ (r.b : ℂ) ≠ 0

def step (r : Rule) : ℕ → ℤ × ℕ → ℤ × ℕ
  | 0, e => e
  | n+1, e =>
    if r.d ≤ digit e.2 r.i then step r n (e.1 * r.a,e.2-r.d*256^r.i)
    else (e.1 * r.b ^ (n+1), e.2)

theorem step_ok {u : ℕ → ℂ} {r : Rule} (hr : Good u r) (n : ℕ) (e : ℤ × ℕ) :
    eval u [r.step n e] = (r.b : ℂ)^n * eval u [e] := by
  induction n generalizing e with
  | zero => simp [step]
  | succ n ih =>
    rw [step]
    split
    · rename_i h
      rw [ih,pow_succ]
      simp only [eval_cons,eval_nil,add_zero,Int.cast_mul]
      rw [(RowLiftAlt.mono_sub_units u (j := r.i) r.d e.2 h).1,← hr.1]
      ring
    · simp [eval_cons]; ring

def run (r : Rule) (P : CPoly) := sumAll (P.map fun t => [r.step r.depth t])

theorem run_ok {u : ℕ → ℂ} {r : Rule} (hr : Good u r) (P : CPoly) :
    eval u (r.run P) = (r.b : ℂ)^r.depth * eval u P := by
  rw [run,eval_sumAll]
  induction P with
  | nil => simp
  | cons t P ih =>
    rw [List.map_cons,sumEval_cons,ih,eval_cons _ t P,mul_add,step_ok hr]
    simp

def reduce : List Rule → CPoly → CPoly
  | [], P => P
  | r :: rs, P => reduce rs (r.run P)

theorem zero {u : ℕ → ℂ} {rs : List Rule} (h : ∀ r ∈ rs, Good u r) {P : CPoly}
    (hz : eval u (reduce rs P) = 0) : eval u P = 0 := by
  induction rs generalizing P with
  | nil => exact hz
  | cons r rs ih =>
    have hr := h r (by simp)
    have hh := ih (fun q hq => h q (by simp [hq])) (P := r.run P) hz
    rw [run_ok hr] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hr.2)

def units (P : CPoly) := sumAll (P.map fun t => [(t.1,cancelCode 2 3 t.2)])

theorem units_ok {u : ℕ → ℂ} (hn : u 2 * u 3 = 1) (P : CPoly) :
    eval u (units P) = eval u P := by
  rw [units,eval_sumAll]
  induction P with
  | nil => simp
  | cons t P ih =>
    rw [List.map_cons,sumEval_cons,ih,eval_cons _ t P]
    simp [cancel_complex u (by decide) hn]

def check (rs : List Rule) (f : Formula) : Bool :=
  f.safe && isNil (reduce rs (units f.poly))

theorem check_ok {rs : List Rule} {f : Formula} (h : check rs f = true)
    (u : ℕ → ℂ) (hn : u 2*u 3 = 1) (hr : ∀ r ∈ rs, Good u r) : f.val u = 0 := by
  simp only [check,Bool.and_eq_true] at h
  rw [← eval_poly u h.1,← units_ok hn]
  exact zero hr (by rw [isNil_eq_true h.2,eval_nil])

end
end Rule
end QS.PressurePlace.LiftJet.Line
