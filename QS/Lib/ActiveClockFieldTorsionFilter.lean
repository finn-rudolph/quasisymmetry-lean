module

public import QS.Lib.ActiveClockFieldTorsionRows
public import QS.Lib.ActiveClockFieldGrade
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Weighted leading forms with both H and the components U,V.
Slots 48 and 49 will be used after translation to the signed direction. -/

@[expose] public section

namespace QS.ActiveClock.Torsion

open Packed RowLift Cert MomentField

noncomputable section

def fixedSlots := coeffs ++ [40,41,42,43]
def uv := fixedSlots ++ [44,45,46]
def shiftedUV := fixedSlots ++ [44,47,48,49]
def deg (m : ℕ) := digit m 45 + digit m 46 + digit m 48 + digit m 49
def scale (t : ℚ) (i : ℕ) :=
  (if i = 44 then (1 : ℚ) else 0) + (if i = 45 then t else 0) +
  (if i = 46 then t else 0) + (if i = 48 then t else 0) + (if i = 49 then t else 0)
def costs (t : ℚ) (m : ℕ) := (digit m 44 : ℚ) + (deg m : ℚ) * t

def accepts (p : Packed) (S : List ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  p.ok && suppOk S 50 (orAll p.terms) &&
    p.terms.all (fun a => test (digit a.2 44) (deg a.2))

def keep (p : Packed) (test : ℕ → ℕ → Bool) : Packed :=
  raw (p.terms.filter fun s => test (digit s.2 44) (deg s.2))

theorem sum_scale (t : ℚ) (m : ℕ) {n : ℕ} (hn : 50 ≤ n) :
    (∑ i ∈ Finset.range n, (digit m i : ℚ) * scale t i) = costs t m := by
  simp only [scale, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  simp (disch := omega) only [ite_eq_left, mul_one]
  unfold costs deg
  push_cast
  ring

variable {K : Type*} [Field K] {x y : ℕ → K} {o : K → ℚ} {t r : ℚ} {p : Packed}
  {S : List ℕ} {test top : ℕ → ℕ → Bool}

theorem mono_form (ho : IsOrder o) {m : ℕ}
    (h : ∀ i, digit m i ≠ 0 → Initial o (x i) (y i) (scale t i)) :
    Initial o (mono x m) (mono y m) (costs t m) := by
  have hh (n : ℕ) : Initial o (∏ i ∈ Finset.range n, x i ^ digit m i)
      (∏ i ∈ Finset.range n, y i ^ digit m i)
      (∑ i ∈ Finset.range n, (digit m i : ℚ) * scale t i) := by
    induction n with
    | zero => simpa using (Initial.refl (OrdGe.of_eq ho.one))
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
      apply ih.mul ho
      by_cases hn : digit m n = 0
      · rw [hn, pow_zero, pow_zero, Nat.cast_zero, zero_mul]
        exact .refl (OrdGe.of_eq ho.one)
      exact (h n hn).pow ho _
  rw [mono_eq_prod _ (le_max_right 50 m), mono_eq_prod y (le_max_right 50 m),
    ← sum_scale t m (le_max_left 50 m)]
  exact hh _

theorem form (ho : IsOrder o) (hc : ∀ a : ℤ, OrdGe o (a : K) 0)
    (hx : ∀ i ∈ S, Initial o (x i) (y i) (scale t i))
    (hp : accepts p S test = true)
    (hl : ∀ d n : ℕ, test d n = true →
      r = (d : ℚ) + n*t ∧ top d n = true ∨ r < (d : ℚ) + n*t ∧ top d n = false) :
    Initial o (val x p) (val y (keep p top)) r := by
  simp only [accepts, Bool.and_eq_true] at hp
  have h : ∀ s ∈ p.terms, Initial o ((s.1 : K) * mono x s.2)
      ((s.1 : K) * mono y s.2) (costs t s.2) ∧ test (digit s.2 44) (deg s.2) = true := by
    intro s hs
    have hm := mono_form (m := s.2) ho (fun i hi =>
      hx i (suppOk_spec hp.1.2 i (Polar.term_support (p := p) hs hi)))
    exact ⟨by simpa only [zero_add] using (Initial.refl (hc s.1)).mul ho hm,
      List.all_eq_true.mp hp.2 _ hs⟩
  change Initial o (eval x p.terms)
    (eval y (p.terms.filter fun s => top (digit s.2 44) (deg s.2))) _
  clear hp
  generalize p.terms = l at *
  induction l with
  | nil => rw [List.filter_nil, eval_nil, eval_nil]; exact .refl (OrdGe.zero _)
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := h a List.mem_cons_self
    have h₃ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [eval_cons, List.filter_cons]
    rcases hl _ _ h₂ with ⟨he, h₄⟩ | ⟨he, h₄⟩
    · rw [h₄, ite_eq_left rfl, eval_cons]
      apply Initial.add _ ho h₃
      rw [he]; exact h₁
    · rw [h₄, ite_eq_right (by decide)]
      simpa only [zero_add] using (Initial.zero (Higher.of_ge h₁.bound he)).add ho h₃

theorem high (ho : IsOrder o) (hc : ∀ a : ℤ, OrdGe o (a : K) 0)
    (hx : ∀ i ∈ S, OrdGe o (x i) (scale t i))
    (hp : accepts p S test = true)
    (hl : ∀ d n : ℕ, test d n = true → r < (d : ℚ) + n*t) :
    Higher o (val x p) r := by
  have hh := form (top := fun _ _ => false) ho hc
    (fun i hi => Initial.refl (hx i hi)) hp (fun d n h => Or.inr ⟨hl d n h,rfl⟩)
  simpa [val,keep,raw,eval_nil] using hh.err

theorem accepts_ok (h : accepts p S test = true) : p.ok = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

end

end QS.ActiveClock.Torsion
