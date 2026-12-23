module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! `ZeroPairingJoin` (`statements/ZeroPairingJoin.md`). The Fourier side of the global estimate:
a continuous periodic function with absolutely summable Fourier coefficients is bounded at the
origin by the sum of their moduli. The weight `modeWeight n = 1/(1+n²)` is summable over `ℤ`;
it dominates the zero mode, the finitely many fixed modes and the `|n|^{-2}` decay of the high
modes at once. -/

@[expose] public section

namespace QS

open Real

/-- Fourier inversion at the origin, for a continuous `T`-periodic function with absolutely
summable coefficients on `[0, T]`. -/
theorem norm_le_tsum_norm_fourierCoeffOn {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f T) (hsum : Summable fun n : ℤ => ‖fourierCoeffOn hT f n‖) :
    ‖f 0‖ ≤ ∑' n : ℤ, ‖fourierCoeffOn hT f n‖ := by
  let _ : Fact (0 < T - 0) := ⟨by linarith⟩
  have hend : f 0 = f (0 + (T - 0)) := by simpa using (hper 0).symm
  let g : C(AddCircle (T - 0), ℂ) :=
    ⟨AddCircle.liftIoc (T - 0) 0 f, AddCircle.liftIoc_continuous hend hf.continuousOn⟩
  have hcoef : ∀ n, fourierCoeff g n = fourierCoeffOn hT f n := fun n => rfl
  have hs : Summable (fourierCoeff g) := by
    refine Summable.of_norm ?_
    simpa only [hcoef] using hsum
  have h := has_pointwise_sum_fourier_series_of_summable hs (0 : AddCircle (T - 0))
  have hg0 : g 0 = f 0 := by
    have hmem : T - 0 ∈ Set.Ioc (0 : ℝ) (0 + (T - 0)) := ⟨by linarith, by linarith⟩
    change AddCircle.liftIoc (T - 0) 0 f 0 = f 0
    rw [← AddCircle.coe_period (p := T - 0), AddCircle.liftIoc_coe_apply hmem, hend,
      zero_add]
  simp only [fourier_eval_zero, smul_eq_mul, mul_one, hg0] at h
  rw [← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simpa only [hcoef] using hsum
  · simp only [hcoef]

/-- The summable weight `1/(1+n²)` of the global estimate. -/
noncomputable def modeWeight (n : ℤ) : ℝ := 1 / (1 + (n : ℝ) ^ 2)

theorem modeWeight_pos (n : ℤ) : 0 < modeWeight n := by
  unfold modeWeight
  positivity

theorem modeWeight_zero : modeWeight 0 = 1 := by simp [modeWeight]

theorem summable_modeWeight : Summable modeWeight := by
  have h1 : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 := summable_one_div_int_pow.2 one_lt_two
  have h2 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all
  refine Summable.of_nonneg_of_le (fun n => (modeWeight_pos n).le) (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · subst hn
    simp [modeWeight]
  · have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    simp only [hn, ite_false, add_zero, modeWeight]
    exact one_div_le_one_div_of_le hn2 (by linarith)

/-- A low mode: a bound `c` for `|n| ≤ n₀` is a weighted bound with factor `1 + n₀²`. -/
theorem le_modeWeight_of_abs_le {n : ℤ} {n₀ : ℕ} (hn : |n| ≤ n₀) :
    1 / (1 + (n₀ : ℝ) ^ 2) ≤ modeWeight n := by
  unfold modeWeight
  have h : (n : ℝ) ^ 2 ≤ (n₀ : ℝ) ^ 2 := by
    have : |(n : ℝ)| ≤ (n₀ : ℝ) := by exact_mod_cast hn
    nlinarith [abs_nonneg (n : ℝ), sq_abs (n : ℝ)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- A high mode: `|n|^{-2} ≤ 2/(1+n²)` for `n ≠ 0`. -/
theorem inv_sq_le_two_modeWeight {n : ℤ} (hn : n ≠ 0) :
    1 / (n : ℝ) ^ 2 ≤ 2 * modeWeight n := by
  unfold modeWeight
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **The summed estimate at one point.** If every coefficient of a continuous periodic function
is at most `b` times the weight, its value at the origin is at most `b` times the total weight. -/
theorem norm_le_of_modeWeight_bound {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f T) {b : ℝ}
    (hb : ∀ n : ℤ, ‖fourierCoeffOn hT f n‖ ≤ b * modeWeight n) :
    ‖f 0‖ ≤ b * ∑' n : ℤ, modeWeight n := by
  have hsum : Summable fun n : ℤ => ‖fourierCoeffOn hT f n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb (summable_modeWeight.mul_left b)
  refine (norm_le_tsum_norm_fourierCoeffOn hT hf hper hsum).trans ?_
  rw [← summable_modeWeight.tsum_mul_left]
  exact hsum.tsum_le_tsum hb (summable_modeWeight.mul_left b)

end QS
