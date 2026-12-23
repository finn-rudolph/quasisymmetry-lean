module

public import QS.Lib.ActiveClockFieldWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Two independent weights for the P4 rows. The first is the degree along the steep ray of
ActiveClockFieldWeight. The other is the order at x comparable to k⁻². A face at the boundary
retains all the terms of maximal second weight. -/

@[expose] public section

namespace QS.ClockCurve.Ray

open MomentField ActiveClock Cert

noncomputable section

def cost (i : ℕ) : ℤ :=
  if i = 0 then -1 else if i = 1 then 1 else if i < 4 then 0
  else if i < 19 then 2 else if i < 21 then 6 else if i < 23 then 12 else 0

def total (m : ℕ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i s => s + (digit m i : ℤ)*cost i)

def limit (b : ℤ) (p : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ r => decide (total a.2 23 ≤ b) && r) p

def edge (b : ℤ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) []
    (fun a _ r => bif decide (total a.2 23 = b) then a :: r else r) p

def top (strict : Bool) (n : ℕ) (b : ℤ) (p : CPoly) : CPoly :=
  if strict then leading n (edge b p) else edge b p

def wtAt (t q : ℚ) (i : ℕ) := (wt i : ℚ)*t - (cost i : ℚ)*q

theorem total_large (m n : ℕ) (hn : 23 ≤ n) : total m n = total m 23 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    change total m n + (digit m n : ℤ)*cost n = _
    have h : cost n = 0 := by unfold cost; split_ifs <;> omega
    rw [h, mul_zero, add_zero, ih]

theorem top_cons (s : Bool) (n : ℕ) (b : ℤ) (a : ℤ × ℕ) (p : CPoly) :
    top s n b (a::p) =
      if total a.2 23 = b ∧ (s = true → wtSum a.2 23 = n)
      then a :: top s n b p else top s n b p := by
  have he : edge b (a::p) =
      (bif decide (total a.2 23 = b) then a :: edge b p else edge b p) := rfl
  unfold top
  rw [he]
  by_cases ha : total a.2 23 = b
  · rw [decide_eq_true ha, Bool.cond_true]
    cases s with
    | false => simp [ha]
    | true =>
      have hl : leading n (a::edge b p) =
          (bif Nat.beq (wtSum a.2 23) n then a :: leading n (edge b p) else leading n (edge b p)) := rfl
      by_cases hh : wtSum a.2 23 = n
      · simp [hl,ha,hh,Nat.beq_refl]
      · have hne := Bool.eq_false_iff.mpr (mt Nat.eq_of_beq_eq_true hh)
        simp [hl,ha,hh,hne]
  · simp [ha]

variable {K : Type*} [Field K] {o : K → ℚ} {u v : ℕ → K} {t q : ℚ}

theorem mono_initial (ho : IsOrder o) (h : ∀ i, Initial o (u i) (v i) (wtAt t q i)) (m : ℕ) :
    Initial o (mono u m) (mono v m) ((wtSum m 23:ℚ)*t - (total m 23:ℚ)*q) := by
  have hn (n : ℕ) : Initial o (∏ i ∈ Finset.range n, u i ^ digit m i)
      (∏ i ∈ Finset.range n, v i ^ digit m i) ((wtSum m n:ℚ)*t - (total m n:ℚ)*q) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, show wtSum m 0 = 0 from rfl,
        show total m 0 = 0 from rfl, Nat.cast_zero, Int.cast_zero, zero_mul, sub_zero]
      exact .refl (OrdGe.of_eq ho.one)
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        show wtSum m (n + 1) = wtSum m n + digit m n * wt n from rfl,
        show total m (n + 1) = total m n + (digit m n : ℤ) * cost n from rfl]
      convert ih.mul ho ((h n).pow ho _) using 1
      unfold wtAt
      push_cast
      ring
  rw [mono_eq_prod u (le_max_right 23 m), mono_eq_prod v (le_max_right 23 m),
    ← wtSum_large m _ (le_max_left 23 m), ← total_large m _ (le_max_left 23 m)]
  exact hn _

theorem row (ho : IsOrder o) (hc : ∀ a : ℤ, OrdGe o (a : K) 0)
    (ht : t ≤ 0) (hq : 0 < q) {s : Bool} (hs : s = true ↔ t < 0)
    (h : ∀ i, Initial o (u i) (v i) (wtAt t q i))
    {p : CPoly} {n : ℕ} {b : ℤ} (hb : bounded n p = true) (hl : limit b p = true) :
    Initial o (eval u p) (eval v (top s n b p)) (n*t - b*q) := by
  induction p with
  | nil =>
    have he : top s n b [] = [] := by cases s <;> rfl
    rw [he, eval_nil, eval_nil]
    exact .refl (OrdGe.zero _)
  | cons a p ih =>
    change (Nat.ble (wtSum a.2 23) n && bounded n p) = true at hb
    change (decide (total a.2 23 ≤ b) && limit b p) = true at hl
    rw [Bool.and_eq_true] at hb hl
    obtain ⟨ha,hb⟩ := hb
    obtain ⟨hd,hl⟩ := hl
    have h₁ : (wtSum a.2 23:ℚ) ≤ n := by exact_mod_cast Nat.ble_eq.mp ha
    have h₂ : (total a.2 23:ℚ) ≤ b := by exact_mod_cast of_decide_eq_true hd
    have hm := (Initial.refl (hc a.1)).mul ho (mono_initial ho h a.2)
    rw [zero_add] at hm
    rw [eval_cons,top_cons]
    split
    · rename_i he
      have hq' : (wtSum a.2 23:ℚ)*t - total a.2 23*q = n*t - b*q := by
        rw [he.1]
        rcases ht.eq_or_lt with h0 | h0
        · rw [h0,mul_zero,mul_zero]
        · rw [he.2 (hs.mpr h0)]
      rw [hq'] at hm
      rw [eval_cons]
      exact hm.add ho (ih hb hl)
    · rename_i he
      have hh : n*t - b*q < (wtSum a.2 23:ℚ)*t - total a.2 23*q := by
        by_cases h₃ : total a.2 23 = b
        · have h₄ : s = true := by by_contra hn; exact he ⟨h₃,fun hh => (hn hh).elim⟩
          have h₅ := lt_of_le_of_ne h₁ (by
            intro heq
            exact he ⟨h₃,fun _ => by exact_mod_cast heq⟩)
          rw [h₃]
          linarith [mul_lt_mul_of_neg_right h₅ (hs.mp h₄)]
        have h₄ := lt_of_le_of_ne h₂ (by exact_mod_cast h₃)
        linarith [mul_le_mul_of_nonpos_right h₁ ht,
          mul_lt_mul_of_pos_right h₄ hq]
      simpa only [zero_add] using (Initial.zero (Higher.of_ge hm.bound hh)).add ho (ih hb hl)

end

end QS.ClockCurve.Ray
