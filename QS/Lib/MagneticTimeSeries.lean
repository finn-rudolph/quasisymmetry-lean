module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Real analyticity of a curve `f : ℝ → F` from factorial bounds on its derivatives.

* `analyticAt_of_iteratedDeriv_bound`: if `f` is smooth on `ball t₀ r` and
  `‖f⁽ⁿ⁺¹⁾ t‖ ≤ C (n+1)! ρⁿ⁺¹` there, then `f` is analytic at `t₀`. Its Taylor series at `t₀`
  converges to `f` on `ball t₀ (min (r/2) (1/(2ρ)))`. -/

public section

namespace QS.MagneticTime

open Set Filter Metric
open scoped Topology Nat ContDiff NNReal ENNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taylor's theorem to the right of `t₀`, with the remainder estimated by the factorial bound. -/
private theorem tendsto_taylor_right {f : ℝ → F} {t₀ r C ρ y : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball t₀ r)) (hρ : 0 ≤ ρ)
    (hb : ∀ n : ℕ, ∀ t ∈ ball t₀ r, ‖iteratedDeriv (n + 1) f t‖ ≤ C * (n + 1)! * ρ ^ (n + 1))
    (hy0 : 0 ≤ y) (hyr : y < r) (hyρ : ρ * y < 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
      ((k ! : ℝ)⁻¹ * y ^ k) • iteratedDeriv k f t₀) atTop (𝓝 (f (t₀ + y))) := by
  rcases eq_or_lt_of_le hy0 with rfl | hy
  · have : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        ((k ! : ℝ)⁻¹ * (0 : ℝ) ^ k) • iteratedDeriv k f t₀ = f t₀ := by
      intro n
      rw [Finset.sum_range_succ']
      simp
    simp only [this, add_zero]
    exact tendsto_const_nhds
  set s : Set ℝ := Icc t₀ (t₀ + y) with hs
  have hst : t₀ < t₀ + y := by linarith
  have hsub : s ⊆ ball t₀ r := by
    intro t ht
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hU : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hst
  have hat : ∀ t ∈ s, ∀ k : ℕ, ContDiffAt ℝ k f t := fun t ht k =>
    ((hf.contDiffAt (isOpen_ball.mem_nhds (hsub ht))).of_le (by exact_mod_cast le_top))
  have hwithin : ∀ t ∈ s, ∀ k : ℕ, iteratedDerivWithin k f s t = iteratedDeriv k f t :=
    fun t ht k => iteratedDerivWithin_eq_iteratedDeriv hU (hat t ht k) ht
  have hrem : ∀ n : ℕ, ‖f (t₀ + y) - ∑ k ∈ Finset.range (n + 1),
      ((k ! : ℝ)⁻¹ * y ^ k) • iteratedDeriv k f t₀‖ ≤ C * (n + 1) * (ρ * y) ^ (n + 1) := by
    intro n
    have hT := taylor_mean_remainder_bound (f := f) (a := t₀) (b := t₀ + y) (x := t₀ + y)
      (C := C * (n + 1)! * ρ ^ (n + 1)) (n := n)
      ((hf.mono hsub).of_le (by exact_mod_cast le_top)) ⟨hst.le, le_rfl⟩
      (fun t ht => by rw [hwithin t ht]; exact hb n t (hsub ht))
    rw [taylor_within_apply] at hT
    have hsum : ∑ k ∈ Finset.range (n + 1),
        ((k ! : ℝ)⁻¹ * (t₀ + y - t₀) ^ k) • iteratedDerivWithin k f s t₀ =
        ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * y ^ k) • iteratedDeriv k f t₀ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hwithin t₀ ⟨le_rfl, hst.le⟩ k]
      ring_nf
    rw [hsum] at hT
    refine hT.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]
    push_cast
    have : (n ! : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hq0 : 0 ≤ ρ * y := mul_nonneg hρ hy0
  have hlim : Tendsto (fun n : ℕ => C * ((n + 1 : ℕ) * (ρ * y) ^ (n + 1))) atTop (𝓝 0) := by
    have h1 := (tendsto_self_mul_const_pow_of_lt_one hq0 hyρ).comp (tendsto_add_atTop_nat 1)
    simpa using h1.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [norm_sub_rev]
  refine (hrem n).trans (le_of_eq ?_)
  push_cast
  ring

/-- Two-sided version: the Taylor series of `f` at `t₀` converges to `f (t₀ + y)`. -/
private theorem tendsto_taylor {f : ℝ → F} {t₀ r C ρ y : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball t₀ r)) (hρ : 0 ≤ ρ)
    (hb : ∀ n : ℕ, ∀ t ∈ ball t₀ r, ‖iteratedDeriv (n + 1) f t‖ ≤ C * (n + 1)! * ρ ^ (n + 1))
    (hyr : |y| < r) (hyρ : ρ * |y| < 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
      ((k ! : ℝ)⁻¹ * y ^ k) • iteratedDeriv k f t₀) atTop (𝓝 (f (t₀ + y))) := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy] at hyr hyρ
    exact tendsto_taylor_right hf hρ hb hy hyr hyρ
  · rw [abs_of_neg hy] at hyr hyρ
    set g : ℝ → F := fun u => f (-u) with hg
    have hgs : ContDiffOn ℝ ∞ g (ball (-t₀) r) := by
      refine hf.comp (contDiff_neg.contDiffOn) ?_
      intro u hu
      rw [mem_ball, Real.dist_eq] at hu ⊢
      rw [show -u - t₀ = -(u - -t₀) by ring, abs_neg]
      exact hu
    have hgb : ∀ n : ℕ, ∀ t ∈ ball (-t₀) r,
        ‖iteratedDeriv (n + 1) g t‖ ≤ C * (n + 1)! * ρ ^ (n + 1) := by
      intro n t ht
      rw [hg, iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine hb n (-t) ?_
      rw [mem_ball, Real.dist_eq] at ht ⊢
      rw [show -t - t₀ = -(t - -t₀) by ring, abs_neg]
      exact ht
    have := tendsto_taylor_right hgs hρ hgb (y := -y) (by linarith) hyr hyρ
    have he : g (-t₀ + -y) = f (t₀ + y) := by simp [hg]; ring_nf
    rw [he] at this
    refine this.congr fun n => Finset.sum_congr rfl fun k _ => ?_
    rw [hg, iteratedDeriv_comp_neg, neg_neg, smul_smul]
    congr 1
    rw [neg_pow y k]
    ring_nf
    rw [mul_comm k 2, pow_mul]
    norm_num

/-- **Analyticity from factorial derivative bounds.** -/
public theorem analyticAt_of_iteratedDeriv_bound {f : ℝ → F} {t₀ r C ρ : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) (hf : ContDiffOn ℝ ∞ f (ball t₀ r))
    (hb : ∀ n : ℕ, ∀ t ∈ ball t₀ r, ‖iteratedDeriv (n + 1) f t‖ ≤ C * (n + 1)! * ρ ^ (n + 1)) :
    AnalyticAt ℝ f t₀ := by
  set c : ℕ → F := fun k => (k ! : ℝ)⁻¹ • iteratedDeriv k f t₀ with hc
  set p : FormalMultilinearSeries ℝ ℝ F :=
    fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (c k) with hp
  set s : ℝ := min (r / 2) (1 / (2 * ρ)) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by positivity)
  have hsr : s < r := (min_le_left _ _).trans_lt (by linarith)
  have hsρ : ρ * s ≤ 1 / 2 := by
    have : s ≤ 1 / (2 * ρ) := min_le_right _ _
    calc ρ * s ≤ ρ * (1 / (2 * ρ)) := by gcongr
      _ = 1 / 2 := by field_simp
  have ht₀ : t₀ ∈ ball t₀ r := mem_ball_self hr
  -- bound on the coefficients
  have hcb : ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u → ‖c k‖ * u ^ k ≤ (‖f t₀‖ + |C|) * (ρ * u) ^ k := by
    intro k u hu
    rcases k with _ | n
    · simp [hc]
    · have h1 := hb n t₀ ht₀
      rw [hc]
      simp only
      rw [norm_smul, norm_inv, Real.norm_natCast]
      have hf0 : (0 : ℝ) < ((n + 1)! : ℝ) := by positivity
      calc ((n + 1)! : ℝ)⁻¹ * ‖iteratedDeriv (n + 1) f t₀‖ * u ^ (n + 1)
          ≤ ((n + 1)! : ℝ)⁻¹ * (C * (n + 1)! * ρ ^ (n + 1)) * u ^ (n + 1) := by gcongr
        _ = C * (ρ * u) ^ (n + 1) := by field_simp; ring
        _ ≤ |C| * (ρ * u) ^ (n + 1) := by gcongr; exact le_abs_self C
        _ ≤ (‖f t₀‖ + |C|) * (ρ * u) ^ (n + 1) := by
          gcongr; linarith [norm_nonneg (f t₀)]
  have hpn : ∀ k : ℕ, ‖p k‖ = ‖c k‖ := fun k => ContinuousMultilinearMap.norm_mkPiRing _
  have hpk : ∀ k : ℕ, ∀ y : ℝ, (p k fun _ => y) = y ^ k • c k := by
    intro k y
    rw [hp]
    simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨p, ENNReal.ofReal s, ?_⟩
  refine ⟨?_, by simpa using hs0, ?_⟩
  · -- radius
    have := p.le_radius_of_bound (‖f t₀‖ + |C|) (r := ⟨s, hs0.le⟩) (fun k => by
      show ‖p k‖ * s ^ k ≤ _
      rw [hpn k]
      refine (hcb k s hs0.le).trans ?_
      calc (‖f t₀‖ + |C|) * (ρ * s) ^ k ≤ (‖f t₀‖ + |C|) * 1 := by
            gcongr
            exact pow_le_one₀ (by positivity) (by linarith)
        _ = ‖f t₀‖ + |C| := mul_one _)
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hs0.le]
    exact this
  · intro y hy
    have hy' : |y| < s := by
      rw [Metric.mem_eball, edist_lt_ofReal, Real.dist_eq, sub_zero] at hy
      exact hy
    have hyr : |y| < r := hy'.trans hsr
    have hyρ : ρ * |y| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hy'.le hρ.le).trans hsρ
    have hsum : Summable fun k => ‖p k fun _ => y‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by positivity) (by linarith : ρ * |y| < 1)).mul_left
          (‖f t₀‖ + |C|))
      rw [hpk, norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
      exact hcb k |y| (abs_nonneg y)
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum, ← tendsto_add_atTop_iff_nat 1]
    have := tendsto_taylor hf hρ.le hb hyr (by linarith)
    refine this.congr fun n => Finset.sum_congr rfl fun k _ => ?_
    rw [hpk, hc]
    simp only [smul_smul]
    ring_nf

end QS.MagneticTime
