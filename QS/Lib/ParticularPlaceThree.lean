module

public import QS.Lib.ParticularPlaceExtra
public import QS.Lib.ParticularPlaceInterval
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! A third small scale superimposed on an open interval. The
retained terms must attain all three degrees simultaneously. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {t s g : F} {v : Valuation F ℤᵐ⁰}
  {w u q : ℕ → ℤ} {A B G d : ℤ} {z : ℕ → F} {a : ℕ → ℂ} {p : CPoly}

def top3 (w u q : ℕ → ℤ) (A B G : ℤ) (p : CPoly) : CPoly :=
  p.filter fun e => decide ((deg w e.2 = A ∧ deg u e.2 = B) ∧ deg q e.2 = G)

theorem Chart.three_limit (l : Chart v t s w u (shift g q z) a)
    (hd : v (t ^ d / s) < 1) (hg : g ≠ 0) (hv : v g < 1)
    {m : ℕ} (ha : deg w m ≤ A) (hb : deg w m + d * (deg u m - B) ≤ A)
    (hq : deg q m ≤ G) :
    HasLimit v (t ^ A * (s ^ B * (g ^ G * mono z m)))
      (if (deg w m = A ∧ deg u m = B) ∧ deg q m = G then mono a m else 0) := by
  have he := l.interval_limit hd ha hb
  unfold shift at he
  rw [mono_mul, mono_weight hg] at he
  have hh := (factor_limit l.place hv hq).mul he l.place
  rw [mul_left_comm _ (t ^ _), mul_left_comm _ (s ^ _), ← mul_assoc (g ^ _),
    ← zpow_add₀ hg, sub_add_cancel] at hh
  convert hh using 1
  by_cases hp : deg w m = A ∧ deg u m = B <;> by_cases hh' : deg q m = G <;> simp [hp, hh']

theorem Chart.three (l : Chart v t s w u (shift g q z) a)
    (hd : v (t ^ d / s) < 1) (hg : g ≠ 0) (hv : v g < 1)
    (h₁ : ends w u A B d p = true) (h₂ : good w q A G p = true)
    (hz : eval z p = 0) : eval a (top3 w u q A B G p) = 0 := by
  suffices he : HasLimit v (t ^ A * (s ^ B * (g ^ G * eval z p))) (eval a (top3 w u q A B G p)) by
    rw [hz, mul_zero, mul_zero, mul_zero] at he
    exact he.unique (limit_zero.mpr (by simp)) l.place
  clear hz
  induction p with
  | nil => simp [HasLimit, top3]
  | cons e p ih =>
    have h : (deg w e.2 ≤ A ∧ deg w e.2 + d * (deg u e.2 - B) ≤ A) ∧
        ends w u A B d p = true := by simpa [ends] using h₁
    have h' : (deg w e.2 ≤ A ∧ deg q e.2 ≤ G) ∧ good w q A G p = true := by
      simpa [good] using h₂
    have hc : HasLimit v (e.1 : F) (e.1 : ℂ) := by
      simpa only [map_intCast] using limit_const v (e.1 : ℂ)
    have he := (hc.mul (l.three_limit hd hg hv h.1.1 h.1.2 h'.1.2) l.place).add
      (ih h.2 h'.2)
    rw [eval_cons, mul_add, mul_add, mul_add, mul_left_comm (g ^ G),
      mul_left_comm (s ^ B), mul_left_comm (t ^ A)]
    simp only [top3, List.filter_cons, decide_eq_true_eq] at he ⊢
    split_ifs at he ⊢ <;> simp_all only [eval_cons, mul_zero, zero_add]

end QS.PressurePlace.Face
