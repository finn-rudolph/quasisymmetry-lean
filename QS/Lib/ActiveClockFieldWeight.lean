module

public import QS.Lib.ActiveClockFieldOrder
import Mathlib.Tactic.Ring

/-! Comparing the full P4 tables with their top weighted parts. -/

@[expose] public section

namespace QS.ActiveClock

open MomentField Cert

noncomputable section

/-- x,p have weight one and Y has weight two, also after differentiating.
The first pair has weight five and the second weight nine. -/
def wt (i : ℕ) : ℕ :=
  if i < 4 then 0 else if i < 12 then 1 else if i < 19 then 2
    else if i < 21 then 5 else if i < 23 then 9 else 0

def wtSum (m : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => Nat.add s (Nat.mul (digit m i) (wt i)))

def leading (n : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) []
    (fun a _ r => bif Nat.beq (wtSum a.2 23) n then a :: r else r) p

def bounded (n : ℕ) (p : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun a _ r => Nat.ble (wtSum a.2 23) n && r) p

theorem wtSum_large (m n : ℕ) (hn : 23 ≤ n) : wtSum m n = wtSum m 23 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    change wtSum m n + digit m n * wt n = _
    have h : wt n = 0 := by unfold wt; split_ifs <;> omega
    rw [h, mul_zero, add_zero, ih]

variable {K : Type*} [Field K] {o : K → ℚ} {u v : ℕ → K} {t : ℚ}

theorem initial_mono (ho : IsOrder o) (h : ∀ i, Initial o (u i) (v i) (wt i * t)) (m : ℕ) :
    Initial o (mono u m) (mono v m) (wtSum m 23 * t) := by
  have hn (n : ℕ) : Initial o (∏ i ∈ Finset.range n, u i ^ digit m i)
      (∏ i ∈ Finset.range n, v i ^ digit m i) (wtSum m n * t) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, show wtSum m 0 = 0 from rfl,
        Nat.cast_zero, zero_mul]
      exact .refl (OrdGe.of_eq ho.one)
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        show wtSum m (n + 1) = wtSum m n + digit m n * wt n from rfl, Nat.cast_add,
        Nat.cast_mul, add_mul, mul_assoc]
      exact ih.mul ho ((h n).pow ho _)
  rw [mono_eq_prod u (le_max_right 23 m), mono_eq_prod v (le_max_right 23 m),
    ← wtSum_large m _ (le_max_left 23 m)]
  exact hn _

theorem initial_eval (ho : IsOrder o) (hc : ∀ a : ℤ, OrdGe o (a : K) 0)
    (ht : t < 0) (h : ∀ i, Initial o (u i) (v i) (wt i * t))
    {p : CPoly} {n : ℕ} (hb : bounded n p = true) :
    Initial o (eval u p) (eval v (leading n p)) (n * t) := by
  induction p with
  | nil =>
    rw [show leading n [] = [] from rfl, eval_nil, eval_nil]
    exact .refl (OrdGe.zero _)
  | cons a p ih =>
    change (Nat.ble (wtSum a.2 23) n && bounded n p) = true at hb
    rw [Bool.and_eq_true] at hb
    obtain ⟨ha, hp⟩ := hb
    have hle := Nat.ble_eq.mp ha
    have hm := (Initial.refl (hc a.1)).mul ho (initial_mono ho h a.2)
    rw [zero_add] at hm
    rw [eval_cons, show leading n (a :: p) =
      (bif Nat.beq (wtSum a.2 23) n then a :: leading n p else leading n p) from rfl]
    rcases hle.eq_or_lt with he | hl
    · rw [he, Nat.beq_refl, Bool.cond_true, eval_cons]
      rw [he] at hm
      exact hm.add ho (ih hp)
    · have hh : Higher o ((a.1 : K) * mono u a.2) (n * t) :=
        Higher.of_ge hm.bound (mul_lt_mul_of_neg_right (by exact_mod_cast hl) ht)
      rw [show Nat.beq (wtSum a.2 23) n = false from Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true hl.ne),
        Bool.cond_false]
      simpa only [zero_add] using (Initial.zero hh).add ho (ih hp)

end

end QS.ActiveClock
