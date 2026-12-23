module

public import QS.Defs.MagneticTime
public import QS.Lib.MagneticTimeTaylor
import QS.Proofs.MagneticTimeSteps
import QS.Lib.MagneticTimeMajorant
import QS.Lib.MagneticTimeSobolev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Basic

/-! The analytic core of `MagneticTimeAnalytic`: factorial bounds for the time coefficients
`bₙ = (B·∇)ⁿ⁻¹B` of a smooth scalar MHD equilibrium and for their spatial derivatives, uniformly
near each point.

Inputs: the recurrences (R1) `trace_jac_rec`, (R2) `skew_jac_rec` (proved,
`QS/Proofs/MagneticTimeRecurrence.lean`) and the analysis interface `exists_normScale`
(`QS/Lib/MagneticTimeSobolev.lean`: the `H⁶` scale on balls; proved). The step estimate
(`QS/Proofs/MagneticTimeSteps.lean`) and the majorant induction
(`QS/Lib/MagneticTimeMajorant.lean`) give `(R − r)ⁿ ‖Xₙ‖_r ≤ ε Lⁿ / n²`; at `r = R/2` the
supremum bound gives `|∂_b (bₙ)_a| ≤ n! K ε ρⁿ` on `ball x₀ (R/2)` with `ρ = 2L/R`. -/

public section

namespace QS.MagneticTime

open Set Metric Finset
open scoped Nat ContDiff

private theorem norm_le_sum_abs (w : E3) : ‖w‖ ≤ ∑ a, |w a| := by
  have hw : w = ∑ a, w a • EuclideanSpace.single a (1 : ℝ) := by
    ext c
    simp [Pi.single_apply]
  calc ‖w‖ = ‖∑ a, w a • EuclideanSpace.single a (1 : ℝ)‖ := by rw [← hw]
    _ ≤ ∑ a, ‖w a • EuclideanSpace.single a (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ a, |w a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
          simp [EuclideanSpace.single, PiLp.norm_single]
        rw [norm_smul, h1, mul_one, Real.norm_eq_abs]

/-- The operator norm is at most nine times a bound on the entries. -/
private theorem opNorm_le_entries (T : E3 →L[ℝ] E3) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a b : Fin 3, |T (EuclideanSpace.single b 1) a| ≤ M) : ‖T‖ ≤ 9 * M := by
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = ∑ b, v b • EuclideanSpace.single b (1 : ℝ) := by
    ext c
    simp [Pi.single_apply]
  have hcol : ∀ b, ‖T (EuclideanSpace.single b 1)‖ ≤ 3 * M := fun b =>
    (norm_le_sum_abs _).trans (by
      calc ∑ a, |T (EuclideanSpace.single b 1) a| ≤ ∑ _a : Fin 3, M :=
            Finset.sum_le_sum fun a _ => h a b
        _ = 3 * M := by simp)
  calc ‖T v‖ = ‖∑ b, v b • T (EuclideanSpace.single b 1)‖ := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul]
    _ ≤ ∑ b, ‖v b • T (EuclideanSpace.single b 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Fin 3, ‖v‖ * (3 * M) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_smul]
        have hvb : ‖v b‖ ≤ ‖v‖ := PiLp.norm_apply_le v b
        gcongr
        exact hcol b
    _ = 9 * M * ‖v‖ := by simp; ring

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {x₀ : E3} {R K : ℝ}
  {N : ℝ → (E3 → ℝ) → ℝ}

private theorem msum_mono (h : IsScalarMHD U B p) (hN : NormScale U x₀ R K N) (k : ℕ) {r r' : ℝ}
    (h1 : R / 2 ≤ r) (h2 : r ≤ r') (h3 : r' ≤ R) :
    msum N r (jac B k) ≤ msum N r' (jac B k) :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    hN.mono r r' _ h1 h2 h3 (contDiffOn_jac h.isOpen h.field_smooth k a b)

/-- The one-step estimate in the form used by `majorant_induction`. -/
private theorem step_all (h : IsScalarMHD U B p) (hN : NormScale U x₀ R K N) (hK : 0 ≤ K)
    (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr1 : R / 2 ≤ r) (hr2 : r < R) :
    msum N r (jac B n) ≤ K * (∑ i ∈ Ioo 0 n, 63 * K * msum N (r + (R - r) / n) (jac B i) *
        msum N (r + (R - r) / n) (jac B (n - i)) +
      ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i), 6 * (K * K) * msum N (r + (R - r) / n) (jac B i) *
        msum N (r + (R - r) / n) (jac B j) * msum N (r + (R - r) / n) (jac B (n - i - j)) +
      (R - r)⁻¹ * (9 * (K * msum N (r + (R - r) / n) (jac B (n - 1)) *
        ∑ b, N R (fun y => B y b)))) := by
  have hBc : ∀ b, ContDiffOn ℝ ∞ (fun y => B y b) U := fun b =>
    (EuclideanSpace.proj b : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn h.field_smooth
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  set D := R - r with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  set δ := D / n with hδ
  have hδ0 : 0 < δ := div_pos hD0 hn0
  have hδD : δ < D := div_lt_self hD0 hn1
  set r' := r + δ with hr'
  have hr'1 : R / 2 ≤ r' := by rw [hr']; linarith
  have hr'2 : r' ≤ R := by rw [hr']; linarith
  have hS1 := step_divCurl h hN n hr1 hδ0 hr'2
  have hS2 := step_trace h hN hK (show 1 ≤ n by omega) hr'1 hr'2
  have hS3 := step_skew h hN hK hn hr'1 hr'2
  have hS4 := step_av h hN hK (show 1 ≤ n by omega) hr'1 hr'2
  have hβ' : ∑ b, N r' (fun y => B y b) ≤ ∑ b, N R (fun y => B y b) :=
    Finset.sum_le_sum fun b _ => hN.mono r' R _ hr'1 hr'2 le_rfl (hBc b)
  set T := N r' (fun y => ∑ a, jac B n y a a)
  set S := ∑ a, ∑ b, N r' (fun y => jac B n y a b - jac B n y b a)
  set α := ∑ a, N r' (fun y => ((n ! : ℝ))⁻¹ * lieCoeff B n y a)
  have hsum : ∑ i ∈ Ioo 0 n, 63 * K * msum N r' (jac B i) * msum N r' (jac B (n - i)) =
      ∑ i ∈ Ioo 0 n, 9 * K * msum N r' (jac B i) * msum N r' (jac B (n - i)) +
      ∑ i ∈ Ioo 0 n, 54 * K * msum N r' (jac B i) * msum N r' (jac B (n - i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hm0 : 0 ≤ K * msum N r' (jac B (n - 1)) := mul_nonneg hK (hN.msum_nonneg _ _)
  have hα : δ⁻¹ * α ≤ D⁻¹ * (9 * (K * msum N r' (jac B (n - 1)) * ∑ b, N R (fun y => B y b))) := by
    calc δ⁻¹ * α ≤ δ⁻¹ * ((n : ℝ)⁻¹ * (9 * (K * msum N r' (jac B (n - 1)) *
          ∑ b, N r' (fun y => B y b)))) := by gcongr
      _ ≤ δ⁻¹ * ((n : ℝ)⁻¹ * (9 * (K * msum N r' (jac B (n - 1)) *
          ∑ b, N R (fun y => B y b)))) := by gcongr
      _ = D⁻¹ * (9 * (K * msum N r' (jac B (n - 1)) * ∑ b, N R (fun y => B y b))) := by
          rw [hδ]; field_simp
  refine hS1.trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [hsum]
  linarith

/-- **Analytic core of `MagneticTimeAnalytic`.** Near every point of `U`, `‖bₙ‖` and `‖D bₙ‖` are
at most `C n! ρⁿ` (`n ≥ 1`), where `bₙ = lieCoeff B n = (B·∇)ⁿ⁻¹B`. Equivalently the Taylor
coefficients `aₙ = bₙ / n!` and `Aₙ = D aₙ` grow at most exponentially on a ball. -/
theorem lieCoeff_bound (h : IsScalarMHD U B p) (hx₀ : x₀ ∈ U) :
    ∃ r C ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∀ n : ℕ, ∀ y ∈ ball x₀ r,
      ‖lieCoeff B (n + 1) y‖ ≤ C * (n + 1)! * ρ ^ (n + 1) ∧
      ‖fderiv ℝ (lieCoeff B (n + 1)) y‖ ≤ C * (n + 1)! * ρ ^ (n + 1) := by
  have hU := h.isOpen
  have hB := h.field_smooth
  obtain ⟨R, K, N, hR, hK, hN⟩ := exists_normScale hU hx₀
  have hX := contDiffOn_jac hU hB
  have hBc : ∀ b, ContDiffOn ℝ ∞ (fun y => B y b) U := fun b =>
    (EuclideanSpace.proj b : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hB
  set β := ∑ b, N R (fun y => B y b) with hβ
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun b _ => hN.nonneg _ _
  have hμ1 : 0 ≤ msum N R (jac B 1) := hN.msum_nonneg _ _
  -- constants
  set A := K ^ 2 + K ^ 3 + 1 with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith [pow_nonneg hK 2, pow_nonneg hK 3]
  set ε := 1 / (30000 * A) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]; nlinarith
  have hεA : 30000 * A * ε = 1 := by rw [hε]; field_simp
  set L := 648 * K ^ 2 * β + R * msum N R (jac B 1) / ε + 1 with hL
  have hL0 : 0 < L := by rw [hL]; positivity
  have h1 : 6048 * K ^ 2 * ε ≤ 1 / 3 := by
    have : K ^ 2 ≤ A := by rw [hA]; nlinarith [pow_nonneg hK 3]
    nlinarith
  have h2 : 9216 * K ^ 3 * ε ^ 2 ≤ 1 / 3 := by
    have : K ^ 3 ≤ A := by rw [hA]; nlinarith [pow_nonneg hK 2]
    have hK3 : 0 ≤ K ^ 3 := pow_nonneg hK 3
    have : 9216 * K ^ 3 * ε ^ 2 ≤ 9216 * K ^ 3 * ε := by
      have : ε ^ 2 ≤ ε := by nlinarith
      gcongr
    nlinarith
  have h3 : 648 * K ^ 2 * β ≤ L := by
    rw [hL]; have : 0 ≤ R * msum N R (jac B 1) / ε := by positivity
    linarith
  -- base case
  have hbase : ∀ r, R / 2 ≤ r → r < R → (R - r) * msum N r (jac B 1) ≤ ε * L := by
    intro r hr1 hr2
    have hm := msum_mono h hN 1 hr1 hr2.le le_rfl
    have hm0 := hN.msum_nonneg r (jac B 1)
    calc (R - r) * msum N r (jac B 1) ≤ R * msum N R (jac B 1) := by
          gcongr
          linarith
      _ = ε * (R * msum N R (jac B 1) / ε) := by field_simp
      _ ≤ ε * L := by
          gcongr
          rw [hL]
          nlinarith [pow_nonneg hK 2]
  have hind := majorant_induction (μ := fun k r => msum N r (jac B k)) hK hβ0 hε0 hL0 h1 h2 h3
    (fun k r => hN.msum_nonneg r _) hbase (fun n hn r hr1 hr2 => step_all h hN hK n hn r hr1 hr2)
  -- at r = R/2
  set ρ := 2 * L / R with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hμR : ∀ n, 1 ≤ n → msum N (R / 2) (jac B n) ≤ ε * ρ ^ n := by
    intro n hn
    have := hind n hn (R / 2) le_rfl (by linarith)
    have hR2 : R - R / 2 = R / 2 := by ring
    rw [hR2] at this
    have hpos : 0 < (R / 2) ^ n := by positivity
    have hn2 : ((n : ℝ) ^ 2)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hb : (R / 2) ^ n * msum N (R / 2) (jac B n) ≤ ε * L ^ n := by
      calc (R / 2) ^ n * msum N (R / 2) (jac B n) ≤ ε * L ^ n * ((n : ℝ) ^ 2)⁻¹ := this
        _ ≤ ε * L ^ n * 1 := by gcongr
        _ = ε * L ^ n := mul_one _
    have hρn : ρ ^ n * (R / 2) ^ n = L ^ n := by
      rw [← mul_pow, hρ]; congr 1; field_simp
    rw [← hρn] at hb
    have : (R / 2) ^ n * msum N (R / 2) (jac B n) ≤ (R / 2) ^ n * (ε * ρ ^ n) := by
      linarith
    exact le_of_mul_le_mul_left this hpos
  -- pointwise bounds on the ball
  have hball : ∀ y ∈ ball x₀ (R / 2), ∀ n, 1 ≤ n →
      ‖fderiv ℝ (lieCoeff B n) y‖ ≤ 9 * ((n ! : ℝ) * (K * (ε * ρ ^ n))) := by
    intro y hy n hn
    refine opNorm_le_entries _ (by positivity) fun a b => ?_
    have hsup := hN.sup _ (hX n a b) y hy
    have hent := hN.entry_le_msum (R / 2) (jac B n) a b
    have hj : |jac B n y a b| ≤ K * (ε * ρ ^ n) :=
      hsup.trans (by gcongr; exact hent.trans (hμR n hn))
    have he : fderiv ℝ (lieCoeff B n) y (EuclideanSpace.single b 1) a =
        (n ! : ℝ) * jac B n y a b := by
      simp only [jac]
      field_simp
    rw [he, abs_mul, Nat.abs_cast]
    gcongr
  set β₀ := ∑ a, N (R / 2) (fun y => B y a) with hβ₀
  have hβ₀0 : 0 ≤ β₀ := Finset.sum_nonneg fun a _ => hN.nonneg _ _
  have hBy : ∀ y ∈ ball x₀ (R / 2), ‖B y‖ ≤ K * β₀ := by
    intro y hy
    refine (norm_le_sum_abs _).trans ?_
    rw [hβ₀, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hN.sup _ (hBc a) y hy
  refine ⟨R / 2, 9 * K * ε + (9 * K ^ 2 * ε * β₀ + K * β₀) / ρ, ρ, by positivity, hρ0, ?_⟩
  intro n y hy
  have hC0 : 0 ≤ (9 * K ^ 2 * ε * β₀ + K * β₀) / ρ := by positivity
  have hfac : (0 : ℝ) < ((n + 1)! : ℝ) := by positivity
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- `b₁ = B`
      have hb1 : lieCoeff B 1 y = B y := lieCoeff_one B y
      rw [hb1]
      refine (hBy y hy).trans ?_
      have : K * β₀ ≤ (9 * K ^ 2 * ε * β₀ + K * β₀) / ρ * ρ := by
        rw [div_mul_cancel₀ _ hρ0.ne']
        nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hK 2) hε0.le) hβ₀0]
      have h9 : 0 ≤ 9 * K * ε * ρ := by positivity
      calc K * β₀ ≤ (9 * K * ε + (9 * K ^ 2 * ε * β₀ + K * β₀) / ρ) * ρ := by nlinarith
        _ = (9 * K * ε + (9 * K ^ 2 * ε * β₀ + K * β₀) / ρ) * (((0 + 1)! : ℕ) : ℝ) * ρ ^ (0 + 1) := by
          simp
    · -- `bₙ₊₁ = D bₙ (B)`
      rw [lieCoeff_succ]
      have hD := hball y hy n hn
      refine ((fderiv ℝ (lieCoeff B n) y).le_opNorm (B y)).trans ?_
      have hfn : (n ! : ℝ) ≤ ((n + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
      calc ‖fderiv ℝ (lieCoeff B n) y‖ * ‖B y‖ ≤ (9 * ((n ! : ℝ) * (K * (ε * ρ ^ n)))) * (K * β₀) := by
            gcongr
            exact hBy y hy
        _ = (9 * K ^ 2 * ε * β₀) / ρ * (n ! : ℝ) * ρ ^ (n + 1) := by
            rw [pow_succ]; field_simp; ring
        _ ≤ (9 * K * ε + (9 * K ^ 2 * ε * β₀ + K * β₀) / ρ) * ((n + 1)! : ℝ) * ρ ^ (n + 1) := by
            have h9 : (9 * K ^ 2 * ε * β₀) / ρ ≤ 9 * K * ε + (9 * K ^ 2 * ε * β₀ + K * β₀) / ρ := by
              have : 0 ≤ 9 * K * ε := by positivity
              have : (9 * K ^ 2 * ε * β₀) / ρ ≤ (9 * K ^ 2 * ε * β₀ + K * β₀) / ρ := by
                gcongr
                nlinarith [mul_nonneg hK hβ₀0]
              linarith
            gcongr
  · have hD := hball y hy (n + 1) (by omega)
    refine hD.trans ?_
    calc 9 * (((n + 1)! : ℝ) * (K * (ε * ρ ^ (n + 1)))) = 9 * K * ε * ((n + 1)! : ℝ) * ρ ^ (n + 1) := by
          ring
      _ ≤ (9 * K * ε + (9 * K ^ 2 * ε * β₀ + K * β₀) / ρ) * ((n + 1)! : ℝ) * ρ ^ (n + 1) := by
          gcongr
          linarith

end QS.MagneticTime
