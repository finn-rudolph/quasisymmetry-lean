module

public import QS.Lib.ParticularPlaceThree
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! At the vanishing quadrupole, R and q can have unrelated orders.
When k²/R, k²/q and k²/(Rq) vanish, only the highest terms linear
in each jet family can contribute. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {t s g : F} {v : Valuation F ℤᵐ⁰}
  {w u q : ℕ → ℤ} {A B G d : ℤ} {z : ℕ → F} {a : ℕ → ℂ} {p : CPoly}

def pairGood (w u q : ℕ → ℤ) (G : ℤ) (p : CPoly) : Bool :=
  p.all fun e => decide (
    (deg w e.2 ≤ -1 ∧ deg u e.2 ≤ -1 ∧ deg q e.2 ≤ G) ∨
    (deg w e.2 ≤ 0 ∧ deg u e.2 ≤ -1 ∧ deg q e.2 ≤ G - 4) ∨
    (deg w e.2 ≤ -1 ∧ deg u e.2 ≤ 0 ∧ deg q e.2 ≤ G - 4) ∨
    (deg w e.2 ≤ 0 ∧ deg u e.2 ≤ 0 ∧ deg q e.2 ≤ G - 6))

theorem Chart.triple_limit (l : Chart v t s w u (shift g q z) a)
    (hg : g ≠ 0) (hv : v g < 1) {m : ℕ} (hw : deg w m ≤ A) (hu : deg u m ≤ B)
    (hq : deg q m ≤ G) :
    HasLimit v (t ^ A * (s ^ B * (g ^ G * mono z m)))
      (if (deg w m = A ∧ deg u m = B) ∧ deg q m = G then mono a m else 0) := by
  have he := l.limit hw hu
  unfold shift at he
  rw [mono_mul, mono_weight hg] at he
  have hh := (factor_limit l.place hv hq).mul he l.place
  rw [mul_left_comm _ (t ^ _), mul_left_comm _ (s ^ _), ← mul_assoc (g ^ _),
    ← zpow_add₀ hg, sub_add_cancel] at hh
  convert hh using 1
  by_cases hp : deg w m = A ∧ deg u m = B <;> by_cases hh' : deg q m = G <;> simp [hp, hh']

theorem Chart.pair_low (l : Chart v t s w u (shift g q z) a)
    (hg : g ≠ 0) (hv : v g < 1) {m : ℕ} (hd : 0 < d)
    (hs : v (t ^ (-1 - A) * (s ^ (-1 - B) * g ^ d)) < 1)
    (h : deg w m ≤ A ∧ deg u m ≤ B ∧ deg q m ≤ G - d) :
    HasLimit v (t ^ (-1 : ℤ) * (s ^ (-1 : ℤ) * (g ^ G * mono z m)))
      (if (deg w m = -1 ∧ deg u m = -1) ∧ deg q m = G then mono a m else 0) := by
  have he := l.triple_limit hg hv h.1 h.2.1 h.2.2
  rw [ite_eq_right_iff.mpr (fun h' => ((h.2.2.trans_lt (sub_lt_self _ hd)).ne h'.2).elim)]
  have hh := (limit_zero.mpr hs).mul he l.place
  rw [zero_mul, show t ^ (-1 - A) * (s ^ (-1 - B) * g ^ d) *
    (t ^ A * (s ^ B * (g ^ (G - d) * mono z m))) =
    t ^ (-1 : ℤ) * (s ^ (-1 : ℤ) * (g ^ G * mono z m)) by
      rw [mul_mul_mul_comm, mul_mul_mul_comm (s ^ _), ← mul_assoc (g ^ _),
        ← zpow_add₀ l.nt, ← zpow_add₀ l.ns, ← zpow_add₀ hg, sub_add_cancel,
        sub_add_cancel, add_sub_cancel]] at hh
  exact hh

theorem Chart.pair (l : Chart v t s w u (shift g q z) a)
    (hg : g ≠ 0) (hv : v g < 1)
    (ht : v (t⁻¹ * g ^ 4) < 1) (hs : v (s⁻¹ * g ^ 4) < 1)
    (hp : v (t⁻¹ * (s⁻¹ * g ^ 6)) < 1)
    (hb : pairGood w u q G p = true) (hz : eval z p = 0) :
    eval a (top3 w u q (-1) (-1) G p) = 0 := by
  suffices he : HasLimit v (t ^ (-1 : ℤ) * (s ^ (-1 : ℤ) * (g ^ G * eval z p)))
      (eval a (top3 w u q (-1) (-1) G p)) by
    rw [hz, mul_zero, mul_zero, mul_zero] at he
    exact he.unique (limit_zero.mpr (by simp)) l.place
  clear hz
  induction p with
  | nil => simp [HasLimit, top3]
  | cons e p ih =>
    simp only [pairGood, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hx : HasLimit v (t ^ (-1 : ℤ) * (s ^ (-1 : ℤ) * (g ^ G * mono z e.2)))
        (if (deg w e.2 = -1 ∧ deg u e.2 = -1) ∧ deg q e.2 = G then mono a e.2 else 0) := by
      rcases hb.1 with h | h | h | h
      · exact l.triple_limit hg hv h.1 h.2.1 h.2.2
      · exact l.pair_low (A := 0) (B := -1) (d := 4) hg hv (by decide) (by simpa using ht) h
      · exact l.pair_low (A := -1) (B := 0) (d := 4) hg hv (by decide) (by simpa using hs) h
      · exact l.pair_low (A := 0) (B := 0) (d := 6) hg hv (by decide) (by simpa using hp) h
    have hc : HasLimit v (e.1 : F) (e.1 : ℂ) := by
      simpa only [map_intCast] using limit_const v (e.1 : ℂ)
    have he := (hc.mul hx l.place).add (ih hb.2)
    rw [eval_cons, mul_add, mul_add, mul_add, mul_left_comm (g ^ G),
      mul_left_comm (s ^ _), mul_left_comm (t ^ _)]
    simp only [top3, List.filter_cons, decide_eq_true_eq] at he ⊢
    split_ifs at he ⊢ <;> simp_all only [eval_cons, mul_zero, zero_add]

end QS.PressurePlace.Face
