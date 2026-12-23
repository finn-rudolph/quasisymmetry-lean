module

public import QS.Lib.ClockRationalProjectionChange
import Mathlib.Tactic.Ring

/-! Certificates for successive necessary conditions. To derive f=0,
check the integer identity ∑ Aᵢ fᵢ = c U f with previous fᵢ and explicit
guards U. Each check validates all exponent additions. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open ActiveClock Packed Cert

noncomputable section

def combination : List (CPoly × Packed) → Packed
  | [] => raw []
  | a :: l => Packed.plus (times (raw a.1) a.2) (combination l)

def zeros (x : ℕ → ℂ) : List (CPoly × Packed) → Prop
  | [] => True
  | a :: l => regular x a.2 ∧ zeros x l

def unitAt (x : ℕ → ℂ) (p : Packed) := p.ok = true → val x p ≠ 0

def test (l : List (CPoly × Packed)) (c : ℤ) (u q : Packed) :=
  check (combination l) (sm c (times u q)) && decide (c ≠ 0)

variable {x : ℕ → ℂ} {p q : Packed}

theorem unitAt.mul (h : unitAt x p) (g : unitAt x q) : unitAt x (times p q) := by
  intro ho
  rw [val_times _ _ _ ho]
  simp only [times,Bool.and_eq_true] at ho
  exact mul_ne_zero (h ho.1.1) (g ho.1.2)

theorem unitAt.pow (h : unitAt x p) (i : ℕ) : unitAt x (raised p i) := by
  induction i with
  | zero => intro _; rw [raised,num _ _ rfl,Int.cast_one]; exact one_ne_zero
  | succ i ih =>
    cases i with
    | zero => rw [raised]; exact h
    | succ i => rw [raised]; exact ih.mul h

theorem unit_var {i : ℕ} (h : x i ≠ 0) : unitAt x (v i) := by
  intro _
  rwa [var _ _ rfl]

theorem unit_one (x : ℕ → ℂ) : unitAt x (const 1) := by
  intro _
  rw [num _ _ rfl,Int.cast_one]
  exact one_ne_zero

theorem zeros.comb {l : List (CPoly × Packed)} (h : zeros x l) :
    regular x (combination l) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih =>
    rw [zeros] at h
    have H : Gives x (raw a.1) (eval x a.1) := fun _ => rfl
    have he := (H.mul h.1).add (ih h.2)
    rw [mul_zero,add_zero] at he
    exact he

theorem derive {l : List (CPoly × Packed)} {c : ℤ}
    (ht : test l c p q = true) (hu : unitAt x p) (h : zeros x l) :
    val x q = 0 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast ht.2
  have he := check_eq x ht.1
  have ho := (Bool.and_eq_true_iff.mp ht.1).1
  have hp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ho).2).1
  have huq := (Bool.and_eq_true_iff.mp hp).2
  rw [h.comb (Bool.and_eq_true_iff.mp ho).1,sm,val_times _ _ _ (Bool.and_eq_true_iff.mp ho).2,
    num _ _ rfl,val_times _ _ _ huq] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hn)).resolve_left
    (hu (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp huq).1).1)

theorem regular_of_eval {p : CPoly} (h : eval x p = 0) : regular x (raw p) := fun _ => h

end
end QS.ClockCurve.Rational.Projection
