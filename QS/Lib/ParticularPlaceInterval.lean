module

public import QS.Lib.ParticularPlaceFace
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Two weights when the second scale lies strictly between t^d and 1.
This avoids extracting any roots of the uniformizer. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert
open scoped LaurentSeries WithZero

def ends (w u : ℕ → ℤ) (A B d : ℤ) (p : CPoly) : Bool :=
  p.all fun e => decide (deg w e.2 ≤ A ∧ deg w e.2 + d * (deg u e.2 - B) ≤ A)

variable {F : IntermediateField ℂ ℂ⸨X⸩} {t s : F} {v : Valuation F ℤᵐ⁰}
  {w u : ℕ → ℤ} {A B d : ℤ} {z : ℕ → F} {a : ℕ → ℂ} {p : CPoly}

theorem Chart.interval_limit (l : Chart v t s w u z a) (hd : v (t ^ d / s) < 1)
    {m : ℕ} (ha : deg w m ≤ A) (hb : deg w m + d * (deg u m - B) ≤ A) :
    HasLimit v (t ^ A * (s ^ B * mono z m))
      (if deg w m = A ∧ deg u m = B then mono a m else 0) := by
  rcases le_or_gt (deg u m) B with hu | hu
  · exact l.limit ha hu
  have hm := limit_mono l.place l.limits m
  rw [mono_mul, mono_mul, mono_weight l.nt, mono_weight l.ns] at hm
  have hs := factor_limit l.place hd hu.le
  rw [ite_eq_right_iff.mpr (fun h => (hu.ne h).elim)] at hs
  have hh := (factor_limit l.place l.st hb).mul (hs.mul hm l.place) l.place
  rw [zero_mul, mul_zero, div_zpow, ← zpow_mul, div_eq_mul_inv, ← zpow_neg, mul_assoc,
    mul_left_comm (s ^ _) (t ^ _), ← mul_assoc (s ^ _), ← zpow_add₀ l.ns, neg_sub,
    sub_add_cancel, ← mul_assoc (t ^ _), ← zpow_add₀ l.nt, ← mul_assoc,
    ← zpow_add₀ l.nt, show A - (deg w m + d * (deg u m - B)) + d * (deg u m - B) + deg w m = A by ring] at hh
  rw [ite_eq_right_iff.mpr (fun h => (hu.ne h.2.symm).elim)]
  exact hh

theorem Chart.interval (l : Chart v t s w u z a) (hd : v (t ^ d / s) < 1)
    (h1 : ends w u A B d p = true) (hz : eval z p = 0) : eval a (top w u A B p) = 0 := by
  suffices he : HasLimit v (t ^ A * (s ^ B * eval z p)) (eval a (top w u A B p)) by
    rw [hz, mul_zero, mul_zero] at he
    exact he.unique (limit_zero.mpr (by simp)) l.place
  clear hz
  induction p with
  | nil => simp [HasLimit, top]
  | cons e p ih =>
    have h : (deg w e.2 ≤ A ∧ deg w e.2 + d * (deg u e.2 - B) ≤ A) ∧
        ends w u A B d p = true := by simpa [ends] using h1
    have hc : HasLimit v (e.1 : F) (e.1 : ℂ) := by
      simpa only [map_intCast] using limit_const v (e.1 : ℂ)
    have he := (hc.mul (l.interval_limit hd h.1.1 h.1.2) l.place).add (ih h.2)
    rw [eval_cons, mul_add, mul_add, mul_left_comm (s ^ B), mul_left_comm (t ^ A)]
    simp only [top, List.filter_cons, decide_eq_true_eq] at he ⊢
    split_ifs at he ⊢ <;> simp_all only [eval_cons, mul_zero, zero_add]

end QS.PressurePlace.Face
