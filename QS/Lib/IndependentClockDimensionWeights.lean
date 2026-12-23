module

public import QS.Lib.ActiveClockFieldPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A second grading of the polar rows of `ActiveClockField`. In addition to
the old grading on A, W and H, give p and Y weight one, 1/(24G)
weight minus two, and allow one extra degree in the correction slots
44, 45 and 46. The two bounds interpolate at any relative rate scale. -/

@[expose] public section

namespace QS.IndependentClock.Pole

open ActiveClock ActiveClock.Polar ActiveClock.Packed Cert RowLift MomentField

noncomputable section

def positive (m : ℕ) :=
  digit m 5 + digit m 12 + digit m 44 + digit m 45 + digit m 46

def totalBound (p : Packed) (d : ℕ) : Bool :=
  p.terms.all fun a => Nat.ble (weight a.2 + positive a.2) (d + 2 * digit a.2 43)

theorem pivot_total : totalBound L 2 = true ∧ totalBound B 3 = true := by
  decide +kernel

theorem derivative_total : totalBound DL 3 = true := by
  decide +kernel

theorem residual_total : totalBound M 6 = true := by
  decide +kernel

def extra (i : ℕ) : ℚ :=
  (if i = 5 then 1 else 0) + (if i = 12 then 1 else 0) +
  (if i = 44 then 1 else 0) + (if i = 45 then 1 else 0) +
  (if i = 46 then 1 else 0) - (if i = 43 then 2 else 0)

theorem sum_extra (m : ℕ) {n : ℕ} (hn : 49 ≤ n) :
    (∑ i ∈ Finset.range n, extra i * digit m i) = positive m - (2 : ℚ) * digit m 43 := by
  simp only [extra, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_range]
  simp (disch := omega) only [ite_eq_left, one_mul, positive, Nat.cast_add]

variable {K : Type*} [Field K] {x : ℕ → K} {o : K → ℚ} {t : ℚ}
  {p : Packed} {n d : ℕ}

def Grading (x : ℕ → K) (o : K → ℚ) (t : ℚ) (is : List ℕ) :=
  ∀ i ∈ is, OrdGe o (x i) (grade i * t - extra i)

theorem mono_bound (ho : IsOrder o) {m : ℕ}
    (h : ∀ i, digit m i ≠ 0 → OrdGe o (x i) (grade i * t - extra i)) :
    OrdGe o (mono x m) (weight m * t - (positive m - (2 : ℚ) * digit m 43)) := by
  have hh (r : ℕ) : OrdGe o (∏ i ∈ Finset.range r, x i ^ digit m i)
      ((↑(∑ i ∈ Finset.range r, grade i * digit m i) : ℚ) * t -
        ∑ i ∈ Finset.range r, extra i * digit m i) := by
    induction r with
    | zero => simpa using (OrdGe.of_eq ho.one)
    | succ r ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.cast_add, add_mul, add_sub_add_comm]
      apply ho.ge_mul ih
      by_cases hn : digit m r = 0
      · rw [hn, pow_zero, mul_zero, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
        exact OrdGe.of_eq ho.one
      rw [Nat.cast_mul, mul_comm (grade r : ℚ), mul_assoc, mul_comm (extra r), ← mul_sub]
      exact ho.ge_pow (h r hn) _
  rw [mono_eq_prod _ (le_max_right 49 m), ← sum_grade m (le_max_left 49 m),
    ← sum_extra m (le_max_left 49 m)]
  exact hh _

theorem initial (ho : IsOrder o) (hc : ∀ a : ℤ, OrdGe o (a : K) 0)
    (ht : t < -1) (hb : limit p n = true) (hd : totalBound p d = true)
    {is : List ℕ} (hs : uses p is = true) (hx : Grading x o t is) :
    Initial o (val x p) (val x (piece p n)) (n * (t+1) - d) := by
  have h : ∀ s ∈ p.terms, weight s.2 ≤ n ∧ OrdGe o ((s.1 : K) * mono x s.2)
      (weight s.2 * (t+1) - d) := by
    intro s hmem
    refine ⟨Nat.ble_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hb).2 s hmem), ?_⟩
    have hm := mono_bound (m := s.2) ho
      (fun i hi => hx i (suppOk_spec hs i (term_support hmem hi)))
    have he := Nat.ble_eq.mp (List.all_eq_true.mp hd s hmem)
    have he' : (weight s.2 : ℚ) + positive s.2 ≤ d + 2 * (digit s.2 43 : ℚ) := by
      exact_mod_cast he
    exact (ho.ge_mul (hc _) hm).mono (by linarith)
  change Initial o (eval x p.terms)
    (eval x (p.terms.filter fun b => Nat.beq (weight b.2) n)) _
  clear hd hb hs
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
      have hh := Higher.of_ge hq (sub_lt_sub_right (mul_lt_mul_of_neg_right
        (show (weight a.2 : ℚ) < n by exact_mod_cast hl) (by linarith : t+1 < 0)) d)
      simpa only [zero_add] using (Initial.zero hh).add ho hi

end

end QS.IndependentClock.Pole
