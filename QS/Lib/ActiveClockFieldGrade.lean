module

public import QS.Lib.ActiveClockFieldLayers
public import QS.Lib.ActiveClockFieldOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Scaling and order bounds for polar polynomials. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Packed Cert RowLift MomentField

noncomputable section

def grade (i : ℕ) : ℕ :=
  (if i = 40 then 1 else 0) + (if i = 41 then 1 else 0) +
  (if i = 42 then 2 else 0) + (if i = 44 then 1 else 0) +
  (if i = 45 then 2 else 0) + (if i = 46 then 2 else 0) +
  (if i = 47 then 3 else 0) + (if i = 48 then 3 else 0)

theorem sum_grade (m : ℕ) {n : ℕ} (hn : 49 ≤ n) :
    (∑ i ∈ Finset.range n, grade i * digit m i) = weight m := by
  simp only [grade, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range]
  simp (disch := omega) only [ite_eq_left, one_mul]
  unfold weight
  ring

variable {K : Type*} [Field K] {x : ℕ → K} {o : K → ℚ} {t : ℚ} {n : ℕ} {p : Packed}

def scaled (e : K) (x : ℕ → K) (i : ℕ) : K := e ^ grade i * x i

theorem mono_scaled (e : K) (x : ℕ → K) (m : ℕ) :
    mono (scaled e x) m = e ^ weight m * mono x m := by
  rw [mono_eq_prod _ (le_max_right 49 m), mono_eq_prod _ (le_max_right 49 m),
    ← sum_grade m (le_max_left 49 m)]
  simp only [scaled, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem mono_ge (ho : IsOrder o) {m : ℕ}
    (h : ∀ i, digit m i ≠ 0 → OrdGe o (x i) (grade i * t)) :
    OrdGe o (mono x m) (weight m * t) := by
  have hh (n : ℕ) : OrdGe o (∏ i ∈ Finset.range n, x i ^ digit m i)
      ((↑(∑ i ∈ Finset.range n, grade i * digit m i) : ℚ) * t) := by
    induction n with
    | zero => simpa using (OrdGe.of_eq ho.one)
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Nat.cast_add, add_mul]
      apply ho.ge_mul ih
      by_cases hn : digit m n = 0
      · rw [hn, pow_zero, mul_zero, Nat.cast_zero, zero_mul]
        exact OrdGe.of_eq ho.one
      rw [Nat.cast_mul, mul_comm (grade n : ℚ), mul_assoc]
      exact ho.ge_pow (h n hn) _
  rw [mono_eq_prod _ (le_max_right 49 m), ← sum_grade m (le_max_left 49 m)]
  exact hh _

theorem term_support {s : ℤ × ℕ} (hs : s ∈ p.terms) {i : ℕ} (hi : digit s.2 i ≠ 0) :
    digit (orAll p.terms) i ≠ 0 :=
  Nat.ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le (digit_le_orAll hs i))

theorem val_initial (ho : IsOrder o) (hc : ∀ a : ℤ, OrdGe o (a : K) 0)
    (ht : t < 0) (hb : limit p n = true)
    (hx : ∀ i, digit (orAll p.terms) i ≠ 0 → OrdGe o (x i) (grade i * t)) :
    Initial o (val x p) (val x (piece p n)) (n * t) := by
  have h : ∀ s ∈ p.terms, weight s.2 ≤ n ∧ OrdGe o ((s.1 : K) * mono x s.2)
      (weight s.2 * t) := by
    intro s hs
    have h' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hb).2 _ hs
    refine ⟨Nat.ble_eq.mp h', ?_⟩
    have hm := mono_ge (m := s.2) ho (fun i hi => hx i (term_support hs hi))
    simpa only [zero_add] using ho.ge_mul (hc s.1) hm
  change Initial o (eval x p.terms)
    (eval x (p.terms.filter fun b => Nat.beq (weight b.2) n)) _
  clear hb hx
  generalize p.terms = l at *
  induction l with
  | nil => rw [List.filter_nil, eval_nil]; exact .refl (OrdGe.zero _)
  | cons a l ih =>
    obtain ⟨ha, hq⟩ := h a List.mem_cons_self
    have hi := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    rw [eval_cons, List.filter_cons]
    rcases ha.eq_or_lt with he | hl
    · rw [he, Nat.beq_refl, ite_eq_left rfl, eval_cons]
      rw [he] at hq
      exact (Initial.refl hq).add ho hi
    · rw [ite_eq_right (fun h => hl.ne (Nat.eq_of_beq_eq_true h))]
      have hh := Higher.of_ge hq (mul_lt_mul_of_neg_right
        (show (weight a.2 : ℚ) < n by exact_mod_cast hl) ht)
      simpa only [zero_add] using (Initial.zero hh).add ho hi

end

end QS.ActiveClock.Polar
