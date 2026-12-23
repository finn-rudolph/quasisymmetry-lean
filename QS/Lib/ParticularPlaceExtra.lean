module

public import QS.Lib.ParticularPlaceFace
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! A third weight at a weakly bounded scale. On the selected
terms that weight must be attained. There is no restriction on
its residue. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {t s g : F} {v : Valuation F ℤᵐ⁰}
  {w u q : ℕ → ℤ} {A B G : ℤ} {z : ℕ → F} {a : ℕ → ℂ} {p : CPoly}

noncomputable def shift (g : F) (q : ℕ → ℤ) (z : ℕ → F) (i : ℕ) :=
  g ^ cap q i * z i

theorem Chart.shift_limit (l : Chart v t s w u (shift g q z) a)
    (hg : g ≠ 0) (hv : v g ≤ 1) {m : ℕ} (hw : deg w m ≤ A) (hu : deg u m ≤ B)
    (hq : deg q m ≤ G) (ht : deg w m = A ∧ deg u m = B → deg q m = G) :
    HasLimit v (t ^ A * (s ^ B * (g ^ G * mono z m)))
      (if deg w m = A ∧ deg u m = B then mono a m else 0) := by
  have he := l.limit hw hu
  unfold shift at he
  rw [mono_mul, mono_weight hg] at he
  by_cases h : deg w m = A ∧ deg u m = B
  · rwa [ht h] at he
  rw [ite_eq_right_iff.mpr (fun h' => (h h').elim)] at he ⊢
  apply limit_zero.mpr
  have hreg : v (g ^ (G - deg q m)) ≤ 1 := by
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr hq), zpow_natCast]
    exact reg_pow hv _
  have hb := mul_small hreg (limit_zero.mp he)
  rwa [mul_left_comm _ (t ^ _), mul_left_comm _ (s ^ _), ← mul_assoc (g ^ _),
    ← zpow_add₀ hg, sub_add_cancel] at hb

theorem Chart.vanish_shift (l : Chart v t s w u (shift g q z) a)
    (hg : g ≠ 0) (hv : v g ≤ 1) (h1 : good w u A B p = true)
    (h2 : good w q A G p = true)
    (h3 : (top w u A B p).all (fun e => decide (deg q e.2 = G)) = true)
    (hz : eval z p = 0) : eval a (top w u A B p) = 0 := by
  suffices he : HasLimit v (t ^ A * (s ^ B * (g ^ G * eval z p))) (eval a (top w u A B p)) by
    rw [hz, mul_zero, mul_zero, mul_zero] at he
    exact he.unique (limit_zero.mpr (by simp)) l.place
  clear hz
  induction p with
  | nil => simp [HasLimit, top]
  | cons e p ih =>
    have h : (deg w e.2 ≤ A ∧ deg u e.2 ≤ B) ∧ good w u A B p = true := by
      simpa [good] using h1
    have h' : (deg w e.2 ≤ A ∧ deg q e.2 ≤ G) ∧ good w q A G p = true := by
      simpa [good] using h2
    have ht : (deg w e.2 = A ∧ deg u e.2 = B → deg q e.2 = G) ∧
        (top w u A B p).all (fun e => decide (deg q e.2 = G)) = true := by
      simp only [top, List.filter_cons, decide_eq_true_eq] at h3 ⊢
      split at h3
      · simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h3
        exact ⟨fun _ => h3.1, h3.2⟩
      · rename_i hn
        exact ⟨fun hx => (hn hx).elim, h3⟩
    have hc : HasLimit v (e.1 : F) (e.1 : ℂ) := by
      simpa only [map_intCast] using limit_const v (e.1 : ℂ)
    have he := (hc.mul (l.shift_limit hg hv h.1.1 h.1.2 h'.1.2 ht.1) l.place).add
      (ih h.2 h'.2 ht.2)
    rw [eval_cons, mul_add, mul_add, mul_add, mul_left_comm (g ^ G),
      mul_left_comm (s ^ B), mul_left_comm (t ^ A)]
    simp only [top, List.filter_cons, decide_eq_true_eq] at he ⊢
    split_ifs at he ⊢ <;> simp_all only [eval_cons, mul_zero, zero_add]

end QS.PressurePlace.Face
