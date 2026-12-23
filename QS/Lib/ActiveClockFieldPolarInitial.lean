module

public import QS.Lib.ActiveClockFieldGrade
import Mathlib.Tactic.Ring

/-! Initial form at possibly vanishing leading components. -/

public section

namespace QS.ActiveClock.Polar

open Packed Cert RowLift MomentField

section

variable {K : Type*} [Field K] {x y : ℕ → K} {o : K → ℚ} {t : ℚ} {n : ℕ} {p : Packed}

theorem mono_initial (ho : IsOrder o) {m : ℕ}
    (h : ∀ i, digit m i ≠ 0 → Initial o (x i) (y i) (grade i * t)) :
    Initial o (mono x m) (mono y m) (weight m * t) := by
  have hh (n : ℕ) : Initial o (∏ i ∈ Finset.range n, x i ^ digit m i)
      (∏ i ∈ Finset.range n, y i ^ digit m i)
      ((↑(∑ i ∈ Finset.range n, grade i * digit m i) : ℚ) * t) := by
    induction n with
    | zero => simpa using (Initial.refl (OrdGe.of_eq ho.one))
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ, Nat.cast_add, add_mul]
      apply ih.mul ho
      by_cases hn : digit m n = 0
      · rw [hn, pow_zero, pow_zero, mul_zero, Nat.cast_zero, zero_mul]
        exact .refl (OrdGe.of_eq ho.one)
      rw [Nat.cast_mul, mul_comm (grade n : ℚ), mul_assoc]
      exact (h n hn).pow ho _
  rw [mono_eq_prod _ (le_max_right 49 m), mono_eq_prod y (le_max_right 49 m), ← sum_grade m (le_max_left 49 m)]
  exact hh _

theorem val_initial_at (ho : IsOrder o) (hc : ∀ a : ℤ, OrdGe o (a : K) 0)
    (ht : t < 0) (hb : limit p n = true)
    (hx : ∀ i, digit (orAll p.terms) i ≠ 0 → Initial o (x i) (y i) (grade i * t)) :
    Initial o (val x p) (val y (piece p n)) (n * t) := by
  have h : ∀ s ∈ p.terms, weight s.2 ≤ n ∧ Initial o ((s.1 : K) * mono x s.2)
      ((s.1 : K) * mono y s.2)
      (weight s.2 * t) := by
    intro s hs
    have h' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hb).2 _ hs
    refine ⟨Nat.ble_eq.mp h', ?_⟩
    have hm := mono_initial (m := s.2) ho (fun i hi => hx i (term_support hs hi))
    simpa only [zero_add] using (Initial.refl (hc s.1)).mul ho hm
  change Initial o (eval x p.terms)
    (eval y (p.terms.filter fun b => Nat.beq (weight b.2) n)) _
  clear hb hx
  generalize p.terms = l at *
  induction l with
  | nil => rw [List.filter_nil, eval_nil, eval_nil]; exact .refl (OrdGe.zero _)
  | cons a l ih =>
    obtain ⟨ha, hq⟩ := h a List.mem_cons_self
    have hi := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    rw [eval_cons, List.filter_cons]
    rcases ha.eq_or_lt with he | hl
    · rw [he, Nat.beq_refl, ite_eq_left rfl, eval_cons]
      rw [he] at hq
      exact hq.add ho hi
    · rw [ite_eq_right (fun h => hl.ne (Nat.eq_of_beq_eq_true h))]
      have hh := Higher.of_ge hq.bound (mul_lt_mul_of_neg_right
        (show (weight a.2 : ℚ) < n by exact_mod_cast hl) ht)
      simpa only [zero_add] using (Initial.zero hh).add ho hi

end

end QS.ActiveClock.Polar
