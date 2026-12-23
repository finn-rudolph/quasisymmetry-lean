module

public import QS.Lib.ClockCurveExclusionShiftPack
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Two endpoint bounds give strict inequality at every
intermediate exponent −2q < t < 0. -/

@[expose] public section

namespace QS.ClockCurve.Tilt

open ActiveClock Packed Cert RowLift MomentField

noncomputable section

def wtAt (t q : ℚ) (i : ℕ) :=
  wt i*t - (if i = 0 then -q else if i = 1 then q else 0)

def debit (q : ℚ) (m n : ℕ) :=
  if n = 0 then 0 else if n = 1 then -(digit m 0 : ℚ)*q else cost m * q

theorem debit_succ (q : ℚ) (m n : ℕ) :
    debit q m (n+1) = debit q m n +
      digit m n * (if n = 0 then -q else if n = 1 then q else 0) := by
  match n with
  | 0 => simp [debit]
  | 1 => simp [debit,cost]; ring
  | n+2 => simp [debit]

theorem deg_large (m n : ℕ) (hn : 46 ≤ n) : deg m n = deg m 46 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    change deg m n + (digit m n : ℤ)*wt n = _
    rw [show wt n = 0 by unfold wt; split_ifs <;> omega, mul_zero, add_zero, ih]

variable {K : Type*} [Field K] {o : K → ℚ} {x : ℕ → K} {t q : ℚ}

theorem mono_bound (ho : IsOrder o) (h : ∀ i ∈ allowed, OrdGe o (x i) (wtAt t q i))
    {m : ℕ} (hs : ∀ i, digit m i ≠ 0 → i ∈ allowed) :
    OrdGe o (mono x m) ((deg m 46:ℚ)*t - (cost m:ℚ)*q) := by
  have hn (n : ℕ) : OrdGe o (∏ i ∈ Finset.range n, x i ^ digit m i)
      ((deg m n:ℚ)*t - debit q m n) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, show deg m 0 = 0 from rfl,
        show debit q m 0 = 0 by simp [debit], Int.cast_zero, zero_mul, sub_zero]
      exact OrdGe.of_eq ho.one
    | succ n ih =>
      rw [Finset.prod_range_succ,
        show deg m (n+1) = deg m n + (digit m n : ℤ) * wt n from rfl, debit_succ]
      by_cases hz : digit m n = 0
      · simpa only [hz,pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero] using! ih
      convert ho.ge_mul ih (ho.ge_pow (h n (hs n hz)) (digit m n)) using 1
      unfold wtAt
      push_cast
      ring
  rw [mono_eq_prod x (le_max_right 46 m), ← deg_large m _ (le_max_left 46 m),
    show (cost m:ℚ)*q = debit q m (max 46 m) by unfold debit; split_ifs <;> first | omega | rfl]
  exact hn _

theorem strict_weight {r : ℤ} {m : ℕ} (ht : t < 0) (hq : -2*q < t)
    (hs : safe r m = true) :
    (4-r/2)*t-r*q < (deg m 46:ℚ)*t - cost m*q := by
  unfold safe at hs
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true hs
  have h₁ : (cost m:ℚ) ≤ r := by exact_mod_cast ha
  have h₂ : (cost m:ℚ) + 2*deg m 46 ≤ 8 := by exact_mod_cast hb
  rcases hc with hc|hc
  · have h₃ : (cost m:ℚ) < r := by exact_mod_cast hc
    linarith [mul_le_mul_of_nonpos_right h₂ ht.le,
      mul_lt_mul_of_pos_right h₃ (by linarith : 0 < 2*q+t)]
  · have h₃ : (cost m:ℚ) + 2*deg m 46 < 8 := by exact_mod_cast hc
    linarith [mul_lt_mul_of_neg_right h₃ ht,
      mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ 2*q+t)]

theorem strict_eval (ho : IsOrder o) (hc : ∀ a : ℤ, OrdGe o (a : K) 0)
    (ht : t < 0) (hq : -2*q < t) (h : ∀ i ∈ allowed, OrdGe o (x i) (wtAt t q i))
    {p : CPoly} {r : ℤ} (hl : bounded r p = true)
    (hs : ∀ a ∈ p, ∀ i, digit a.2 i ≠ 0 → i ∈ allowed) :
    Higher o (eval x p) ((4-(r:ℚ)/2)*t-r*q) := by
  induction p with
  | nil => rw [eval_nil]; exact Or.inl rfl
  | cons a p ih =>
    change (safe r a.2 && bounded r p) = true at hl
    rw [Bool.and_eq_true] at hl
    rw [eval_cons]
    have hh := ho.ge_mul (hc a.1) (mono_bound ho h (hs a (by simp)))
    rw [zero_add] at hh
    exact (Higher.of_ge hh (strict_weight ht hq hl.1)).add ho
      (ih hl.2 (fun b hb => hs b (List.mem_cons_of_mem _ hb)))

theorem verified (ho : IsOrder o) (hc : ∀ a : ℤ, OrdGe o (a : K) 0)
    (ht : t < 0) (hq : -2*q < t) (h : ∀ i ∈ allowed, OrdGe o (x i) (wtAt t q i))
    (hr : ∀ a ∈ rules, a.Holds x) {p : Packed} {r : ℤ} {b : K} (he : Gives x p b)
    (hl : test r (p.rewriteAll rules) = true) :
    Higher o b ((4-(r:ℚ)/2)*t-r*q) := by
  simp only [test,Bool.and_eq_true] at hl
  rw [← he.rewriteAll hr hl.1.1]
  apply strict_eval ho hc ht hq h hl.2
  intro a ha i hi
  exact suppOk_spec hl.1.2 i (Nat.ne_of_gt (lt_of_lt_of_le
    (Nat.pos_of_ne_zero hi) (digit_le_orAll ha i)))

end

end QS.ClockCurve.Tilt
