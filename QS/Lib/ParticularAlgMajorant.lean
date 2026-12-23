module

public import QS.Lib.TaylorFieldSeries
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taylor estimates for polynomial ODEs. The weights telescope and
absorb convolution with a fixed loss, independent of the cutoff. -/

@[expose] public section

namespace QS.ParticularAlg.Majorant

open Finset PowerSeries

noncomputable section

def w (i : ℕ) : ℝ := 1 / (((i : ℝ) + 1) * (i + 2))

theorem pos (i : ℕ) : 0 < w i := by unfold w; positivity

theorem ratio (i : ℕ) : w i ≤ 3 * w (i+1) := by
  unfold w
  push_cast
  field_simp
  nlinarith

theorem small (i : ℕ) : w i ≤ 1 := by
  unfold w
  field_simp
  nlinarith

private theorem partialSum (n : ℕ) : ∑ i ∈ range n, w i = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold w
    push_cast
    field_simp
    ring

private theorem pointwise (i j : ℕ) :
    w i * w j ≤ 4 * w (i + j) * (w i + w j) := by
  unfold w
  push_cast
  field_simp
  nlinarith [sq_nonneg ((i : ℝ) - j)]

private theorem sum_left (n : ℕ) : ∑ p ∈ antidiagonal n, w p.1 ≤ 1 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => w i), partialSum]
  exact sub_le_self _ (by positivity)

theorem convolution (n : ℕ) :
    ∑ p ∈ antidiagonal n, w p.1 * w p.2 ≤ 8 * w n := by
  have hr : ∑ p ∈ antidiagonal n, w p.2 ≤ 1 := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact sum_left n
  calc
    _ ≤ ∑ p ∈ antidiagonal n, 4 * w n * (w p.1 + w p.2) := by
      apply sum_le_sum
      intro p hp
      simpa only [mem_antidiagonal.mp hp] using pointwise p.1 p.2
    _ = 4 * w n * ((∑ p ∈ antidiagonal n, w p.1) + ∑ p ∈ antidiagonal n, w p.2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ 4 * w n * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add (sum_left n) hr) (by have := pos n; positivity)
    _ = _ := by ring

/-- Truncated geometric estimate with summable weights. -/
def Bound (m : ℕ) (R A : ℝ) (p : ℝ⟦X⟧) : Prop :=
  ∀ i ≤ m, ‖coeff i p‖ ≤ A * R ^ i * w i

variable {R A B : ℝ} {p q : ℝ⟦X⟧} {m : ℕ}

theorem Bound.add (hp : Bound m R A p) (hq : Bound m R B q) : Bound m R (A + B) (p + q) := by
  intro i hi
  rw [map_add, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hp i hi) (hq i hi))

theorem Bound.mul (hR : 0 ≤ R) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : Bound m R A p) (hq : Bound m R B q) :
    Bound m R (8 * A * B) (p * q) := by
  intro i hi
  rw [coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ antidiagonal i, A * B * R ^ i * (w x.1 * w x.2) := by
      apply sum_le_sum
      intro x hx
      have he : x.1 + x.2 = i := mem_antidiagonal.mp hx
      have hl := hp x.1 (by omega)
      have hr := hq x.2 (by omega)
      rw [norm_mul]
      refine (mul_le_mul hl hr (norm_nonneg _) ((norm_nonneg _).trans hl)).trans_eq ?_
      rw [← he, pow_add]
      ring
    _ ≤ A * B * R ^ i * (8 * w i) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (convolution i) (by positivity)
    _ = _ := by ring

theorem const_bound (hR : 0 ≤ R) (c : ℝ) :
    Bound m R (2 * ‖c‖) (C c) := by
  intro i _
  cases i with
  | zero => simp [w]; linarith
  | succ n =>
    have := pos (n+1)
    simp only [coeff_C, Nat.succ_ne_zero, ↓reduceIte, norm_zero]
    positivity

end

end QS.ParticularAlg.Majorant
