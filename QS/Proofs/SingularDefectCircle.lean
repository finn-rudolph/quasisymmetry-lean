module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact

/-! Bounds on the circle for the base step of the jet induction: a `2π`-periodic function of zero
mean is bounded by `2π` times a bound of its derivative, and a periodic zero-mean solution of
`k' + A k = s` with `‖A^N‖` small is bounded by a multiple of a bound of `s` (iterate the
first bound on `A^l k` downwards in `l`). -/

public section

namespace QS.SingularDefect

open Set

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A periodic function of zero mean is bounded by `2π` times a bound of its derivative. -/
theorem circle_bound {f φ : ℝ → F} (hf : ∀ t, HasDerivAt f (φ t) t)
    (hper : ∀ t, f (t + 2 * Real.pi) = f t) (hmean : ∫ t in (0 : ℝ)..2 * Real.pi, f t = 0)
    {M : ℝ} (hM : ∀ t, ‖φ t‖ ≤ M) (v : ℝ) : ‖f v‖ ≤ 2 * Real.pi * M := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hp : Function.Periodic f (2 * Real.pi) := hper
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hmean' : ∫ t in v..v + 2 * Real.pi, f t = 0 := by
    rw [hp.intervalIntegral_add_eq v 0]; simpa using hmean
  have hlip : ∀ t ∈ Icc v (v + 2 * Real.pi), ‖f t - f v‖ ≤ M * (t - v) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ => (hf t).hasDerivWithinAt)
      (fun t _ => hM t)
  have key : (2 * Real.pi) • f v = ∫ t in v..v + 2 * Real.pi, (f v - f t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      hmean', sub_zero, intervalIntegral.integral_const]
    congr 1; ring
  have hb : ‖∫ t in v..v + 2 * Real.pi, (f v - f t)‖ ≤
      (M * (2 * Real.pi)) * |v + 2 * Real.pi - v| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by linarith)] at ht
    have h1 := hlip t ⟨ht.1.le, ht.2⟩
    rw [norm_sub_rev]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    linarith [ht.2]
  rw [← key, norm_smul, Real.norm_eq_abs, abs_of_pos hπ, show v + 2 * Real.pi - v =
    2 * Real.pi by ring, abs_of_pos hπ] at hb
  nlinarith [norm_nonneg (f v)]

theorem pow_apply_le {A : F →L[ℝ] F} {a : ℝ} (ha : ‖A‖ ≤ a) (l : ℕ) (x : F) :
    ‖(A ^ l) x‖ ≤ a ^ l * ‖x‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ' A l, ContinuousLinearMap.mul_apply, pow_succ' a l, mul_assoc]
    refine (A.le_opNorm _).trans ?_
    exact mul_le_mul ha ih (norm_nonneg _) ((norm_nonneg _).trans ha)

/-- One step of the downward iteration: a bound for `A^{l+1} k` gives one for `A^l k`. -/
theorem circle_step {k k' s : ℝ → F} {A : F →L[ℝ] F}
    (hk : ∀ t, HasDerivAt k (k' t) t) (heq : ∀ t, k' t + A (k t) = s t)
    (hper : ∀ t, k (t + 2 * Real.pi) = k t) (hmean : ∫ t in (0 : ℝ)..2 * Real.pi, k t = 0)
    {S a : ℝ} (hS : ∀ t, ‖s t‖ ≤ S) (ha : ‖A‖ ≤ a) (l : ℕ) {B : ℝ}
    (hB : ∀ t, ‖(A ^ (l + 1)) (k t)‖ ≤ B) (v : ℝ) :
    ‖(A ^ l) (k v)‖ ≤ 2 * Real.pi * (a ^ l * S + B) := by
  have hc : Continuous k := continuous_iff_continuousAt.2 fun t => (hk t).continuousAt
  refine circle_bound (f := fun t => (A ^ l) (k t)) (φ := fun t => (A ^ l) (k' t))
    (fun t => (A ^ l).hasFDerivAt.comp_hasDerivAt t (hk t)) (fun t => by simp only [hper t])
    ?_ (fun t => ?_) v
  · rw [(A ^ l).intervalIntegral_comp_comm (hc.intervalIntegrable _ _), hmean, map_zero]
  · have h1 : k' t = s t - A (k t) := by rw [← heq t]; abel
    rw [h1, map_sub, show (A ^ l) (A (k t)) = (A ^ (l + 1)) (k t) by
      rw [pow_succ]; rfl]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hB t))
    exact (pow_apply_le ha l _).trans
      (mul_le_mul_of_nonneg_left (hS t) (pow_nonneg ((norm_nonneg _).trans ha) _))

/-- The downward iteration, from `A^N k` to `k`. -/
theorem circle_iterate {k k' s : ℝ → F} {A : F →L[ℝ] F}
    (hk : ∀ t, HasDerivAt k (k' t) t) (heq : ∀ t, k' t + A (k t) = s t)
    (hper : ∀ t, k (t + 2 * Real.pi) = k t) (hmean : ∫ t in (0 : ℝ)..2 * Real.pi, k t = 0)
    {S a : ℝ} (hS : ∀ t, ‖s t‖ ≤ S) (ha : ‖A‖ ≤ a) {N : ℕ} {K : ℝ} (hK : ∀ t, ‖k t‖ ≤ K) :
    ∀ j l : ℕ, l + j = N → ∀ t, ‖(A ^ l) (k t)‖ ≤
      ∑ i ∈ Finset.range j, (2 * Real.pi) ^ (i + 1) * a ^ (l + i) * S +
        (2 * Real.pi) ^ j * (‖A ^ N‖ * K) := by
  intro j
  induction j with
  | zero =>
    intro l hl t
    simp only [add_zero] at hl
    subst hl
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
    exact ((A ^ l).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK t) (norm_nonneg _))
  | succ j ih =>
    intro l hl t
    have h1 := circle_step hk heq hper hmean hS ha l (ih (l + 1) (by omega)) t
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_range_succ', mul_add, mul_add, Finset.mul_sum]
    have e : ∀ i ∈ Finset.range j, 2 * Real.pi * ((2 * Real.pi) ^ (i + 1) * a ^ (l + 1 + i) * S) =
        (2 * Real.pi) ^ (i + 1 + 1) * a ^ (l + (i + 1)) * S := by
      intro i _; rw [show l + 1 + i = l + (i + 1) by ring]; ring
    rw [Finset.sum_congr rfl e]
    ring

/-- **The base estimate on the circle.** A periodic zero-mean solution of `k' + A k = s` with
`(2π)^N ‖A^N‖ ≤ 1/2` is bounded by `2 Σ_{i<N} (2π)^{i+1} a^i S` when `‖s‖ ≤ S`, `‖A‖ ≤ a`. -/
theorem nilpotent_circle_bound {k k' s : ℝ → F} {A : F →L[ℝ] F}
    (hk : ∀ t, HasDerivAt k (k' t) t) (heq : ∀ t, k' t + A (k t) = s t)
    (hper : ∀ t, k (t + 2 * Real.pi) = k t) (hmean : ∫ t in (0 : ℝ)..2 * Real.pi, k t = 0)
    {S a : ℝ} (hS : ∀ t, ‖s t‖ ≤ S) (ha : ‖A‖ ≤ a) {N : ℕ}
    (hN : (2 * Real.pi) ^ N * ‖A ^ N‖ ≤ 1 / 2) (v : ℝ) :
    ‖k v‖ ≤ 2 * ∑ i ∈ Finset.range N, (2 * Real.pi) ^ (i + 1) * a ^ i * S := by
  have hc : Continuous k := continuous_iff_continuousAt.2 fun t => (hk t).continuousAt
  have hπ : 0 < 2 * Real.pi := by positivity
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hπ.le)
    (hc.norm.continuousOn (s := Icc 0 (2 * Real.pi)))
  have hmax : ∀ t, ‖k t‖ ≤ ‖k t₀‖ := by
    intro t
    obtain ⟨y, hy, hyt⟩ := (show Function.Periodic k (2 * Real.pi) from hper).exists_mem_Ico₀ hπ t
    rw [hyt]
    exact ht₀ (Ico_subset_Icc_self hy)
  have h1 := circle_iterate (N := N) hk heq hper hmean hS ha hmax N 0 (by simp) t₀
  simp only [pow_zero, ContinuousLinearMap.one_apply, zero_add] at h1
  have h2 : (2 * Real.pi) ^ N * (‖A ^ N‖ * ‖k t₀‖) ≤ 1 / 2 * ‖k t₀‖ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN (norm_nonneg _)
  refine (hmax v).trans ?_
  linarith
