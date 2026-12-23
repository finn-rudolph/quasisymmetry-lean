module

public import QS.Lib.ParticularPlaceWeight
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.PressurePlace.Face

open Cert
open scoped LaurentSeries WithZero

def good (w u : ℕ → ℤ) (A B : ℤ) (p : CPoly) : Bool :=
  p.all fun e => decide (deg w e.2 ≤ A ∧ deg u e.2 ≤ B)

def top (w u : ℕ → ℤ) (A B : ℤ) (p : CPoly) : CPoly :=
  p.filter fun e => decide (deg w e.2 = A ∧ deg u e.2 = B)

variable {F : IntermediateField ℂ ℂ⸨X⸩} {t s : F} {v : Valuation F ℤᵐ⁰}
  {w u : ℕ → ℤ} {A B : ℤ} {z : ℕ → F} {a : ℕ → ℂ} {p : CPoly}

theorem Chart.top_limit (l : Chart v t s w u z a) (hg : good w u A B p = true) :
    HasLimit v (t ^ A * (s ^ B * eval z p)) (eval a (top w u A B p)) := by
  induction p with
  | nil => simp [top, HasLimit]
  | cons e p ih =>
    have h : (deg w e.2 ≤ A ∧ deg u e.2 ≤ B) ∧ good w u A B p = true := by
      simpa [good] using hg
    have hc : HasLimit v (e.1 : F) (e.1 : ℂ) := by
      simpa only [map_intCast] using limit_const v (e.1 : ℂ)
    have he := (hc.mul (l.limit h.1.1 h.1.2) l.place).add (ih h.2)
    rw [eval_cons, mul_add, mul_add, mul_left_comm (s ^ B), mul_left_comm (t ^ A)]
    simp only [top, List.filter_cons, decide_eq_true_eq] at he ⊢
    split_ifs at he ⊢ <;> simp_all only [eval_cons, mul_zero, zero_add]

theorem Chart.vanish (l : Chart v t s w u z a) (hg : good w u A B p = true)
    (hz : eval z p = 0) : eval a (top w u A B p) = 0 := by
  have he := l.top_limit hg
  rw [hz, mul_zero, mul_zero] at he
  exact he.unique (limit_zero.mpr (by simp)) l.place

end QS.PressurePlace.Face
