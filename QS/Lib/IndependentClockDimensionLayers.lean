module

public import QS.Lib.IndependentClockDimensionWeights
import Mathlib.Tactic.Ring

/-! Keep the first two layers of each polar row in a subring. The
scale is the reciprocal of p, including a negative weight on slot 43. -/

@[expose] public section

namespace QS.IndependentClock.Pole

open ActiveClock ActiveClock.Polar ActiveClock.Packed Cert RowLift

noncomputable section

def up (i : ℕ) := grade i +
  ((if i = 5 then 1 else 0) + (if i = 12 then 1 else 0) +
  (if i = 44 then 1 else 0) + (if i = 45 then 1 else 0) + (if i = 46 then 1 else 0))

def down (i : ℕ) := if i = 43 then 2 else 0

def layer (p : Packed) (n : ℕ) : Packed :=
  raw (p.terms.filter fun b => Nat.beq (weight b.2 + positive b.2) (n+2*digit b.2 43))

theorem sum_up (m : ℕ) {n : ℕ} (hn : 49 ≤ n) :
    (∑ i ∈ Finset.range n, up i * digit m i) = weight m + positive m := by
  simp only [up, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range, sum_grade _ hn]
  simp (disch := omega) only [ite_eq_left, one_mul, positive]

theorem sum_down (m : ℕ) {n : ℕ} (hn : 49 ≤ n) :
    (∑ i ∈ Finset.range n, down i * digit m i) = 2*digit m 43 := by
  simp only [down, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
  simp (disch := omega) only [ite_eq_left]

variable {K : Type*} [Field K] {R : Subring K} {x : ℕ → K} {y : ℕ → R}
  {e : R} {p : Packed} {n : ℕ} {is : List ℕ}

def Weighted (e : R) (x : ℕ → K) (y : ℕ → R) (is : List ℕ) :=
  ∀ i ∈ is, e.val ^ up i*x i = e.val ^ down i*(y i).val

theorem mono_weighted (m : ℕ)
    (h : ∀ i, digit m i ≠ 0 → e.val ^ up i*x i = e.val ^ down i*(y i).val) :
    e.val ^ (weight m + positive m)*mono x m = e.val ^ (2*digit m 43)*(mono y m).val := by
  rw [mono_eq_prod _ (le_max_right 49 m), mono_eq_prod _ (le_max_right 49 m),
    ← sum_up m (le_max_left 49 m), ← sum_down m (le_max_left 49 m)]
  change _ = _ * R.subtype _
  simp only [map_prod,map_pow,← Finset.prod_pow_eq_pow_sum,pow_mul,← Finset.prod_mul_distrib,
    ← mul_pow]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hh : digit m i = 0
  · rw [hh,pow_zero,pow_zero]
  rw [h i hh]
  rfl

theorem two_layers (he : e.val ≠ 0) (hw : Weighted e x y is)
    (hs : uses p is = true) (hd : totalBound p (n+1) = true) :
    ∃ u : R, e.val^(n+1)*val x p = (val y (layer p (n+1))+e*val y (layer p n)+e^2*u).val := by
  have h (s) (hm : s ∈ p.terms) :
      weight s.2 + positive s.2 ≤ n+1+2*digit s.2 43 ∧
      e.val^(weight s.2+positive s.2)*mono x s.2 =
        e.val^(2*digit s.2 43)*(mono y s.2).val :=
    ⟨Nat.ble_eq.mp (List.all_eq_true.mp hd s hm),mono_weighted _ fun i hi =>
      hw i (suppOk_spec hs i (term_support hm hi))⟩
  unfold layer val raw
  clear hs hd
  generalize p.terms = l at *
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons s l ih =>
    obtain ⟨u,hu⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨hl,ht⟩ := h s List.mem_cons_self
    simp only [eval_cons,List.filter_cons]
    by_cases h₁ : weight s.2+positive s.2 = n+1+2*digit s.2 43
    · have h₀ : weight s.2+positive s.2 ≠ n+2*digit s.2 43 := by omega
      rw [ite_eq_left (show Nat.beq _ _ = true from Nat.beq_eq.mpr h₁),
        ite_eq_right (fun h => h₀ (Nat.eq_of_beq_eq_true h)),eval_cons]
      rw [h₁, pow_add, mul_comm (e.val^(n+1)), mul_assoc] at ht
      have ht' := mul_left_cancel₀ (pow_ne_zero _ he) ht
      refine ⟨u,?_⟩
      rw [mul_add,hu,mul_left_comm,ht']
      simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_intCast]
      ring
    rw [ite_eq_right (fun h => h₁ (Nat.eq_of_beq_eq_true h))]
    by_cases h₀ : weight s.2+positive s.2 = n+2*digit s.2 43
    · rw [ite_eq_left (show Nat.beq _ _ = true from Nat.beq_eq.mpr h₀),eval_cons]
      rw [h₀, pow_add, mul_comm (e.val^n),mul_assoc] at ht
      have ht' := mul_left_cancel₀ (pow_ne_zero _ he) ht
      refine ⟨u,?_⟩
      rw [mul_add,hu,pow_succ,mul_left_comm, mul_right_comm _ e.val,ht']
      simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_intCast]
      ring
    rw [ite_eq_right (fun h => h₀ (Nat.eq_of_beq_eq_true h))]
    let k := n+1+2*digit s.2 43-(weight s.2+positive s.2)-2
    have ht' : e.val^(n+1)*mono x s.2 = e.val^(2+k)*(mono y s.2).val := by
      apply mul_left_cancel₀ (pow_ne_zero (2*digit s.2 43) he)
      rw [← mul_assoc, ← pow_add, show 2*digit s.2 43+(n+1) =
        2+k+(weight s.2+positive s.2) by unfold k; omega,pow_add,mul_assoc,ht,mul_left_comm]
    refine ⟨(s.1:R)*e^k*mono y s.2+u,?_⟩
    rw [mul_add,hu,mul_left_comm,ht',pow_add]
    simp only [Subring.coe_add,Subring.coe_mul,Subring.coe_intCast,Subring.coe_pow]
    ring

end
end QS.IndependentClock.Pole
