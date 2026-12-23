module

public import QS.Lib.MagneticTimeNorms
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import QS.Lib.MagneticTimeDivCurl
import QS.Lib.MagneticTimeEmbedding
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! A concrete instance of the analysis interface `NormScale`: the Sobolev scale
`N_k` on the closed balls `B_r = closedBall x₀ (min r R)` inside `U`,

`N₀ r f = ‖f‖_{L²(B_r)}`, `N_{k+1} r f = N_k r f + Σ_c N_k r (∂_c f)`, used with `k = 6`.

Proved here: the seminorm, congruence and monotonicity fields, smooth cutoffs (`exists_cutoff`),
and the div–curl field, by induction on `k` from the interior `L²` estimate `interior_divCurl`
(`QS/Lib/MagneticTimeDivCurl.lean`; derivatives commute with div and curl by the symmetry of
`D²v`).

The supremum field `sobN_sup` and the algebra field `sobN_mul` are proved from the Sobolev
embedding `sobN_sup_ball` (`H²(B_r) ⊂ C⁰(B_r)` uniformly for `r ∈ [R/2, R]`, from
`ball_sup_le` in `QS/Lib/MagneticTimeEmbedding.lean`), by the Leibniz rule in the recursive
scale (`sobN_mul_split`: in each term of `∂^β (f g)`, `|β| ≤ 6`, one factor carries at most
three derivatives and is bounded in supremum). -/

public section

namespace QS.MagneticTime

open MeasureTheory Metric Set
open scoped ContDiff

/-- `L²` norm on `closedBall x₀ (min r R)`. -/
@[expose] noncomputable def l2N (x₀ : E3) (R r : ℝ) (f : E3 → ℝ) : ℝ :=
  Real.sqrt (∫ y in closedBall x₀ (min r R), f y ^ 2)

/-- The Sobolev scale: `N₀ = L²`, `N_{k+1} f = N_k f + Σ_c N_k (∂_c f)`. -/
@[expose] noncomputable def sobN (x₀ : E3) (R : ℝ) : ℕ → ℝ → (E3 → ℝ) → ℝ
  | 0 => l2N x₀ R
  | k + 1 => fun r f => sobN x₀ R k r f +
      ∑ c : Fin 3, sobN x₀ R k r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1))

theorem sobN_zero (x₀ : E3) (R r : ℝ) (f : E3 → ℝ) : sobN x₀ R 0 r f = l2N x₀ R r f := rfl

theorem sobN_succ (x₀ : E3) (R : ℝ) (k : ℕ) (r : ℝ) (f : E3 → ℝ) :
    sobN x₀ R (k + 1) r f = sobN x₀ R k r f +
      ∑ c : Fin 3, sobN x₀ R k r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) := rfl

/-! ### Elementary inequalities -/

private theorem le_sqrt_sq' (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero_of_nonpos h.le]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact h.le

private theorem sqrt_add_le' (x y : ℝ) : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hx := le_sqrt_sq' x
  have hy := le_sqrt_sq' y
  calc Real.sqrt (x + y) ≤ Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y])
    _ = Real.sqrt x + Real.sqrt y := Real.sqrt_sq (by positivity)

private theorem sqrt_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, x i) ≤ ∑ i ∈ s, Real.sqrt (x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (sqrt_add_le' _ _).trans (add_le_add_right ih _)

/-- Minkowski's inequality in `L²(S)`, through Cauchy–Schwarz (a nonnegative quadratic). -/
private theorem l2_add {S : Set E3} {f g : E3 → ℝ} (hf : IntegrableOn (fun y => f y ^ 2) S)
    (hg : IntegrableOn (fun y => g y ^ 2) S) (hfg : IntegrableOn (fun y => f y * g y) S) :
    Real.sqrt (∫ y in S, (f + g) y ^ 2) ≤
      Real.sqrt (∫ y in S, f y ^ 2) + Real.sqrt (∫ y in S, g y ^ 2) := by
  set A := ∫ y in S, f y ^ 2 with hAdef
  set B := ∫ y in S, g y ^ 2 with hBdef
  set P := ∫ y in S, f y * g y with hPdef
  have hA : 0 ≤ A := integral_nonneg fun y => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun y => sq_nonneg _
  have hquad : ∀ t : ℝ, ∫ y in S, (f y + t * g y) ^ 2 = A + 2 * t * P + t ^ 2 * B := by
    intro t
    have e : (fun y => (f y + t * g y) ^ 2) =
        fun y => f y ^ 2 + (2 * t) * (f y * g y) + t ^ 2 * g y ^ 2 := by
      funext y
      ring
    have i1 : IntegrableOn (fun y => (2 * t) * (f y * g y)) S := hfg.const_mul _
    have i2 : IntegrableOn (fun y => t ^ 2 * g y ^ 2) S := hg.const_mul _
    have i3 : IntegrableOn (fun y => f y ^ 2 + (2 * t) * (f y * g y)) S := hf.add i1
    rw [e, integral_add i3 i2, integral_add hf i1, integral_const_mul, integral_const_mul]
  have hCS : P ^ 2 ≤ A * B := by
    have h := discrim_le_zero (a := B) (b := 2 * P) (c := A) fun t => by
      have h0 : 0 ≤ ∫ y in S, (f y + t * g y) ^ 2 := integral_nonneg fun y => sq_nonneg _
      rw [hquad t] at h0
      nlinarith [h0]
    rw [discrim] at h
    nlinarith
  have hP : P ≤ Real.sqrt A * Real.sqrt B := by
    have h : |P| ≤ Real.sqrt A * Real.sqrt B := by
      rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hCS
    exact (le_abs_self P).trans h
  have hsum : ∫ y in S, (f + g) y ^ 2 = A + 2 * P + B := by
    have h := hquad 1
    simp only [one_mul, mul_one, one_pow] at h
    simpa only [Pi.add_apply] using h
  rw [hsum]
  calc Real.sqrt (A + 2 * P + B) ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB])
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (by positivity)

/-! ### The seminorm fields -/

section Fields

variable {U : Set E3} {x₀ : E3} {R : ℝ}

private theorem ball_sub (hR : closedBall x₀ R ⊆ U) (r : ℝ) : closedBall x₀ (min r R) ⊆ U :=
  (closedBall_subset_closedBall (min_le_right _ _)).trans hR

private theorem intOn_mul (hR : closedBall x₀ R ⊆ U) {f g : E3 → ℝ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (r : ℝ) :
    IntegrableOn (fun y => f y * g y) (closedBall x₀ (min r R)) :=
  ((hf.mul hg).mono (ball_sub hR r)).integrableOn_compact (isCompact_closedBall _ _)

private theorem intOn_sq (hR : closedBall x₀ R ⊆ U) {f : E3 → ℝ} (hf : ContinuousOn f U) (r : ℝ) :
    IntegrableOn (fun y => f y ^ 2) (closedBall x₀ (min r R)) :=
  ((hf.pow 2).mono (ball_sub hR r)).integrableOn_compact (isCompact_closedBall _ _)

private theorem cdo_deriv (hU : IsOpen U) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (c : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem eqOn_deriv (hU : IsOpen U) {f g : E3 → ℝ} (h : EqOn f g U) (c : Fin 3) :
    EqOn (fun y => fderiv ℝ f y (EuclideanSpace.single c 1))
      (fun y => fderiv ℝ g y (EuclideanSpace.single c 1)) U := fun y hy => by
  have h' : f =ᶠ[nhds y] g := Filter.eventually_of_mem (hU.mem_nhds hy) h
  simp only [h'.fderiv_eq]

private theorem diffAt (hU : IsOpen U) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {y : E3}
    (hy : y ∈ U) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)

theorem sobN_nonneg (x₀ : E3) (R : ℝ) (k : ℕ) (r : ℝ) (f : E3 → ℝ) : 0 ≤ sobN x₀ R k r f := by
  induction k generalizing f with
  | zero => exact Real.sqrt_nonneg _
  | succ k ih => exact add_nonneg (ih f) (Finset.sum_nonneg fun c _ => ih _)

theorem sobN_congr (hU : IsOpen U) (hR : closedBall x₀ R ⊆ U) (k : ℕ) (r : ℝ) {f g : E3 → ℝ}
    (h : EqOn f g U) : sobN x₀ R k r f = sobN x₀ R k r g := by
  induction k generalizing f g with
  | zero =>
    simp only [sobN_zero, l2N]
    congr 1
    exact setIntegral_congr_fun measurableSet_closedBall fun y hy => by
      simp only [h (ball_sub hR r hy)]
  | succ k ih =>
    rw [sobN_succ, sobN_succ, ih h]
    congr 1
    exact Finset.sum_congr rfl fun c _ => ih (eqOn_deriv hU h c)

theorem sobN_mono (hU : IsOpen U) (hR : closedBall x₀ R ⊆ U) (k : ℕ) {r r' : ℝ} (hrr : r ≤ r')
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) : sobN x₀ R k r f ≤ sobN x₀ R k r' f := by
  induction k generalizing f with
  | zero =>
    simp only [sobN_zero, l2N]
    refine Real.sqrt_le_sqrt (setIntegral_mono_set (intOn_sq hR hf.continuousOn r')
      (Filter.Eventually.of_forall fun y => sq_nonneg _) ?_)
    exact ae_of_all _ fun y hy => closedBall_subset_closedBall (min_le_min_right R hrr) hy
  | succ k ih =>
    rw [sobN_succ, sobN_succ]
    exact add_le_add (ih hf) (Finset.sum_le_sum fun c _ => ih (cdo_deriv hU hf c))

theorem sobN_add (hU : IsOpen U) (hR : closedBall x₀ R ⊆ U) (k : ℕ) (r : ℝ) {f g : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    sobN x₀ R k r (f + g) ≤ sobN x₀ R k r f + sobN x₀ R k r g := by
  induction k generalizing f g with
  | zero =>
    simp only [sobN_zero, l2N]
    exact l2_add (intOn_sq hR hf.continuousOn r) (intOn_sq hR hg.continuousOn r)
      (intOn_mul hR hf.continuousOn hg.continuousOn r)
  | succ k ih =>
    rw [sobN_succ, sobN_succ, sobN_succ]
    have hd : ∀ c : Fin 3, sobN x₀ R k r (fun y => fderiv ℝ (f + g) y (EuclideanSpace.single c 1)) =
        sobN x₀ R k r ((fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) +
          (fun y => fderiv ℝ g y (EuclideanSpace.single c 1))) := fun c =>
      sobN_congr hU hR k r fun y hy => by
        simp only [Pi.add_apply]
        rw [fderiv_add (diffAt hU hf hy) (diffAt hU hg hy)]
        rfl
    simp only [hd]
    have h1 := ih hf hg
    have h2 : ∀ c : Fin 3, sobN x₀ R k r ((fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) +
        (fun y => fderiv ℝ g y (EuclideanSpace.single c 1))) ≤
        sobN x₀ R k r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) +
          sobN x₀ R k r (fun y => fderiv ℝ g y (EuclideanSpace.single c 1)) := fun c =>
      ih (cdo_deriv hU hf c) (cdo_deriv hU hg c)
    have h3 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h2 c
    rw [Finset.sum_add_distrib] at h3
    linarith

theorem sobN_smul (hU : IsOpen U) (hR : closedBall x₀ R ⊆ U) (k : ℕ) (r c : ℝ) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : sobN x₀ R k r (c • f) = |c| * sobN x₀ R k r f := by
  induction k generalizing f with
  | zero =>
    simp only [sobN_zero, l2N]
    have e : (fun y => (c • f) y ^ 2) = fun y => c ^ 2 * f y ^ 2 := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [e, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  | succ k ih =>
    rw [sobN_succ, sobN_succ, ih hf, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← ih (cdo_deriv hU hf b)]
    exact sobN_congr hU hR k r fun y hy => by
      simp only [Pi.smul_apply]
      rw [fderiv_const_smul (diffAt hU hf hy)]
      rfl

end Fields

/-! ### The div–curl field -/

private theorem smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with h0 | h0
  · have he : Real.smoothTransition =ᶠ[nhds t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds h0) fun s hs =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [he.deriv_eq]
    simp
  rcases le_or_gt t 1 with h1 | h1
  · have h := hC t ⟨h0, h1⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have he : Real.smoothTransition =ᶠ[nhds t] fun _ => 1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds h1) fun s hs =>
        Real.smoothTransition.one_of_one_le (le_of_lt hs)
    rw [he.deriv_eq]
    simp

/-- **Cutoff functions**: smooth, `|χ| ≤ 1`, `χ = 1` on `ball x₀ (r + δ/2)`, supported in
`closedBall x₀ (r + δ)`, with `|∂_c χ| ≤ C₀/δ`:
`χ y = smoothTransition ((ρ₂² − |y − x₀|²)/(ρ₂² − ρ₁²))` with `ρ₁ = r + δ/2`, `ρ₂ = r + 3δ/4`. -/
theorem exists_cutoff : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (x₀ : E3) (r δ : ℝ), 0 ≤ r → 0 < δ →
    ∃ χ : E3 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, |χ y| ≤ 1) ∧ (∀ y ∈ ball x₀ (r + δ / 2), χ y = 1) ∧
      tsupport χ ⊆ closedBall x₀ (r + δ) ∧
      ∀ y (c : Fin 3), |fderiv ℝ χ y (EuclideanSpace.single c 1)| ≤ C₀ / δ := by
  obtain ⟨C, hC0, hC⟩ := smoothTransition_deriv_bound
  refine ⟨8 * C, by positivity, fun x₀ r δ hr hδ => ?_⟩
  set ρ₁ := r + δ / 2 with hρ₁
  set ρ₂ := r + 3 * δ / 4 with hρ₂
  set d := ρ₂ ^ 2 - ρ₁ ^ 2 with hd
  have hd0 : 0 < d := by
    rw [hd, hρ₁, hρ₂]
    nlinarith
  set g : E3 → ℝ := fun y => (ρ₂ ^ 2 - ‖y - x₀‖ ^ 2) / d with hg
  set χ : E3 → ℝ := fun y => Real.smoothTransition (g y) with hχ
  have hgd : ∀ y, HasFDerivAt g ((-d⁻¹) • (2 • (innerSL ℝ (y - x₀)).comp
      (ContinuousLinearMap.id ℝ E3))) y := by
    intro y
    have h1 : HasFDerivAt (fun y : E3 => ‖y - x₀‖ ^ 2)
        (2 • (innerSL ℝ (y - x₀)).comp (ContinuousLinearMap.id ℝ E3)) y :=
      ((hasFDerivAt_id y).sub_const x₀).norm_sq
    have h2 := (h1.const_sub (ρ₂ ^ 2)).mul_const d⁻¹
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext w
      simp
    · exact Filter.Eventually.of_forall fun z => by simp [hg, div_eq_mul_inv]
  have hgc : ContDiff ℝ ∞ g := by
    have : ContDiff ℝ ∞ (fun y : E3 => ‖y - x₀‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    exact (contDiff_const.sub this).div_const d
  refine ⟨χ, (Real.smoothTransition.contDiff (n := ⊤)).comp hgc, fun y => ?_, fun y hy => ?_,
    ?_, fun y c => ?_⟩
  · rw [abs_le]
    exact ⟨by linarith [Real.smoothTransition.nonneg (g y)], Real.smoothTransition.le_one _⟩
  · apply Real.smoothTransition.one_of_one_le
    rw [mem_ball, dist_eq_norm] at hy
    have hn : ‖y - x₀‖ ^ 2 < ρ₁ ^ 2 := by
      have := norm_nonneg (y - x₀)
      nlinarith
    rw [hg, le_div_iff₀ hd0, hd]
    linarith
  · refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    by_contra hcon
    rw [not_le] at hcon
    apply hy
    apply Real.smoothTransition.zero_of_nonpos
    have hn : ρ₂ ^ 2 ≤ ‖y - x₀‖ ^ 2 := by
      have : ρ₂ ≤ ‖y - x₀‖ := by rw [hρ₂]; linarith
      nlinarith [show (0 : ℝ) ≤ ρ₂ by rw [hρ₂]; positivity]
    rw [hg]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
  · have hT : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (g y)) (g y) :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero |>.differentiableAt
        |>.hasDerivAt
    have hF := hT.comp_hasFDerivAt y (hgd y)
    rw [show χ = Real.smoothTransition ∘ g from rfl, hF.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    set e : E3 := EuclideanSpace.single c 1
    have he : ‖e‖ = 1 := by simp [e]
    have hin : |inner ℝ (y - x₀) e| ≤ ‖y - x₀‖ := by
      have := abs_real_inner_le_norm (y - x₀) e
      rwa [he, mul_one] at this
    rcases le_or_gt ‖y - x₀‖ ρ₂ with hy | hy
    · -- the inner factor is at most `2ρ₂/d ≤ 8/δ`
      have hρ : 0 < ρ₂ := by rw [hρ₂]; positivity
      have hdρ : δ / 4 * ρ₂ ≤ d := by
        rw [hd, hρ₁, hρ₂]
        nlinarith
      have hfac : |d⁻¹ * (2 * inner ℝ (y - x₀) e)| ≤ 8 / δ := by
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hd0, abs_two]
        rw [inv_mul_le_iff₀ hd0]
        calc 2 * |inner ℝ (y - x₀) e| ≤ 2 * ρ₂ := by linarith
          _ = 8 / δ * (δ / 4 * ρ₂) := by field_simp; ring
          _ ≤ 8 / δ * d := mul_le_mul_of_nonneg_left hdρ (by positivity)
          _ = d * (8 / δ) := mul_comm _ _
      calc |deriv Real.smoothTransition (g y) * (-d⁻¹ * (2 * inner ℝ (y - x₀) e))|
          = |deriv Real.smoothTransition (g y)| * |d⁻¹ * (2 * inner ℝ (y - x₀) e)| := by
            rw [abs_mul, neg_mul, abs_neg]
        _ ≤ C * (8 / δ) := mul_le_mul (hC _) hfac (abs_nonneg _) hC0
        _ = 8 * C / δ := by ring
    · -- outside the support the derivative of the transition vanishes
      have hneg : g y < 0 := by
        have hn : ρ₂ ^ 2 < ‖y - x₀‖ ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ ρ₂ by rw [hρ₂]; positivity]
        rw [hg]
        exact div_neg_of_neg_of_pos (by linarith) hd0
      have he0 : Real.smoothTransition =ᶠ[nhds (g y)] fun _ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hneg) fun s hs =>
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [he0.deriv_eq]
      simp only [deriv_const', zero_mul, abs_zero]
      positivity

private theorem sqrt_bound (X C : Fin 3 → Fin 3 → ℝ) (D : ℝ) (V : Fin 3 → ℝ) (M : ℝ)
    (hX : ∀ a b, 0 ≤ X a b) (hC : ∀ a b, 0 ≤ C a b) (hD : 0 ≤ D) (hV : ∀ a, 0 ≤ V a)
    (hM : 0 ≤ M)
    (h : ∑ a, ∑ b, X a b ≤ 2 * D + 3 / 2 * ∑ a, ∑ b, C a b + 15 * M ^ 2 * ∑ a, V a) :
    ∑ a, ∑ b, Real.sqrt (X a b) ≤
      36 * (Real.sqrt D + ∑ a, ∑ b, Real.sqrt (C a b) + M * ∑ a, Real.sqrt (V a)) := by
  set T := ∑ a, ∑ b, X a b
  have h1 : ∑ a, ∑ b, Real.sqrt (X a b) ≤ 9 * Real.sqrt T := by
    have hle : ∀ a b, Real.sqrt (X a b) ≤ Real.sqrt T := fun a b => by
      apply Real.sqrt_le_sqrt
      calc X a b ≤ ∑ b', X a b' :=
            Finset.single_le_sum (fun b' _ => hX a b') (Finset.mem_univ b)
        _ ≤ T := Finset.single_le_sum (f := fun a' => ∑ b', X a' b')
            (fun a' _ => Finset.sum_nonneg fun b' _ => hX a' b') (Finset.mem_univ a)
    have e9 : ∑ a : Fin 3, ∑ b : Fin 3, Real.sqrt T = 9 * Real.sqrt T := by
      simp only [Fin.sum_univ_three]
      ring
    calc ∑ a, ∑ b, Real.sqrt (X a b) ≤ ∑ a : Fin 3, ∑ b : Fin 3, Real.sqrt T :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hle a b
      _ = 9 * Real.sqrt T := e9
  have hCs : 0 ≤ ∑ a, ∑ b, C a b := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC a b
  have hVs : 0 ≤ ∑ a, V a := Finset.sum_nonneg fun a _ => hV a
  have hT : T ≤ 16 * (D + ∑ a, ∑ b, C a b + M ^ 2 * ∑ a, V a) := by
    nlinarith [mul_nonneg (sq_nonneg M) hVs]
  have hsq : Real.sqrt T ≤ 4 * Real.sqrt (D + ∑ a, ∑ b, C a b + M ^ 2 * ∑ a, V a) := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    calc Real.sqrt T ≤ Real.sqrt (16 * (D + ∑ a, ∑ b, C a b + M ^ 2 * ∑ a, V a)) :=
          Real.sqrt_le_sqrt hT
      _ = 4 * Real.sqrt (D + ∑ a, ∑ b, C a b + M ^ 2 * ∑ a, V a) := by
          rw [Real.sqrt_mul (by norm_num), h16]
  have hs1 := sqrt_add_le' (D + ∑ a, ∑ b, C a b) (M ^ 2 * ∑ a, V a)
  have hs2 := sqrt_add_le' D (∑ a, ∑ b, C a b)
  have hs3 : Real.sqrt (∑ a, ∑ b, C a b) ≤ ∑ a, ∑ b, Real.sqrt (C a b) :=
    (sqrt_sum_le _ _).trans (Finset.sum_le_sum fun a _ => sqrt_sum_le _ _)
  have hs4 : Real.sqrt (M ^ 2 * ∑ a, V a) ≤ M * ∑ a, Real.sqrt (V a) := by
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
    exact mul_le_mul_of_nonneg_left (sqrt_sum_le _ _) hM
  linarith

section DivCurl

variable {U : Set E3} {x₀ : E3} {R : ℝ}

private theorem d2_hasFDerivAt (hU : IsOpen U) {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U)
    {y : E3} (hy : y ∈ U) : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) y) y :=
  (((hv.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 1) (by simp)).differentiableAt
    one_ne_zero).hasFDerivAt

private theorem hasFDerivAt_vec (hU : IsOpen U) {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U)
    {y : E3} (hy : y ∈ U) (e : E3) :
    HasFDerivAt (fun z => fderiv ℝ v z e) ((fderiv ℝ (fderiv ℝ v) y).flip e) y := by
  have h := (d2_hasFDerivAt hU hv hy).clm_apply (hasFDerivAt_const e y)
  refine h.congr_fderiv ?_
  ext w
  simp

private theorem hasFDerivAt_ent (hU : IsOpen U) {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U)
    {y : E3} (hy : y ∈ U) (e : E3) (a : Fin 3) :
    HasFDerivAt (fun z => fderiv ℝ v z e a)
      ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).comp ((fderiv ℝ (fderiv ℝ v) y).flip e)) y :=
  (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).hasFDerivAt.comp y (hasFDerivAt_vec hU hv hy e)

private theorem symm_d2 (hU : IsOpen U) {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U) {y : E3}
    (hy : y ∈ U) (e e' : E3) :
    fderiv ℝ (fderiv ℝ v) y e e' = fderiv ℝ (fderiv ℝ v) y e' e :=
  ((hv.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by simp)) e e'

/-- `∂_b (∂_c v)_a = ∂_c (∂_b v_a)`. -/
private theorem eqOn_E1 (hU : IsOpen U) {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U) (a b c : Fin 3) :
    EqOn (fun y => fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single c 1)) y
        (EuclideanSpace.single b 1) a)
      (fun y => fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single b 1) a) y
        (EuclideanSpace.single c 1)) U := fun y hy => by
  simp only [(hasFDerivAt_vec hU hv hy _).fderiv, (hasFDerivAt_ent hU hv hy _ a).fderiv,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.flip_apply,
    PiLp.proj_apply]
  rw [symm_d2 hU hv hy]

/-- `div (∂_c v) = ∂_c (div v)`. -/
private theorem eqOn_E2 (hU : IsOpen U) {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U) (c : Fin 3) :
    EqOn (fun y => ∑ a : Fin 3, fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single c 1)) y
        (EuclideanSpace.single a 1) a)
      (fun y => fderiv ℝ (fun z => ∑ a : Fin 3, fderiv ℝ v z (EuclideanSpace.single a 1) a) y
        (EuclideanSpace.single c 1)) U := fun y hy => by
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    hasFDerivAt_ent hU hv hy (EuclideanSpace.single a 1) a
  simp only [hs.fderiv, (hasFDerivAt_vec hU hv hy _).fderiv, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply, PiLp.proj_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [symm_d2 hU hv hy]

/-- `curl (∂_c v) = ∂_c (curl v)`. -/
private theorem eqOn_E3 (hU : IsOpen U) {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U) (a b c : Fin 3) :
    EqOn (fun y => fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single c 1)) y
        (EuclideanSpace.single b 1) a -
        fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single c 1)) y
          (EuclideanSpace.single a 1) b)
      (fun y => fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single b 1) a -
        fderiv ℝ v z (EuclideanSpace.single a 1) b) y (EuclideanSpace.single c 1)) U :=
  fun y hy => by
  have hs := (hasFDerivAt_ent hU hv hy (EuclideanSpace.single b 1) a).fun_sub
    (hasFDerivAt_ent hU hv hy (EuclideanSpace.single a 1) b)
  simp only [hs.fderiv, (hasFDerivAt_vec hU hv hy _).fderiv, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.flip_apply,
    PiLp.proj_apply]
  rw [symm_d2 hU hv hy (EuclideanSpace.single b 1), symm_d2 hU hv hy (EuclideanSpace.single a 1)]

/-- `(∂_c v)_a = ∂_c v_a`. -/
private theorem eqOn_E4 (hU : IsOpen U) {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U) (a c : Fin 3) :
    EqOn (fun y => fderiv ℝ v y (EuclideanSpace.single c 1) a)
      (fun y => fderiv ℝ (fun z => v z a) y (EuclideanSpace.single c 1)) U := fun y hy => by
  have h := (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).hasFDerivAt.comp y
    ((hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  simp only
  rw [show (fun z => v z a) = (EuclideanSpace.proj a : E3 →L[ℝ] ℝ) ∘ v from rfl, h.fderiv]
  rfl

/-- The div–curl estimate at level `k`, for all smooth fields. -/
private def DCProp (U : Set E3) (x₀ : E3) (R K : ℝ) (k : ℕ) : Prop :=
  ∀ (r δ : ℝ) (v : E3 → E3), 0 ≤ r → 0 < δ → r + δ ≤ R → ContDiffOn ℝ ∞ v U →
    ∑ a : Fin 3, ∑ b : Fin 3, sobN x₀ R k r (fun y => fderiv ℝ v y (EuclideanSpace.single b 1) a) ≤
      K * (sobN x₀ R k (r + δ)
          (fun y => ∑ a : Fin 3, fderiv ℝ v y (EuclideanSpace.single a 1) a) +
        ∑ a : Fin 3, ∑ b : Fin 3, sobN x₀ R k (r + δ)
          (fun y => fderiv ℝ v y (EuclideanSpace.single b 1) a -
            fderiv ℝ v y (EuclideanSpace.single a 1) b) +
        δ⁻¹ * ∑ a : Fin 3, sobN x₀ R k (r + δ) (fun y => v y a))

private theorem divCurl_zero (hU : IsOpen U) (hR : closedBall x₀ R ⊆ U) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hcut : ∀ (r δ : ℝ), 0 ≤ r → 0 < δ → ∃ χ : E3 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, |χ y| ≤ 1) ∧
      (∀ y ∈ ball x₀ (r + δ / 2), χ y = 1) ∧ tsupport χ ⊆ closedBall x₀ (r + δ) ∧
      ∀ y (c : Fin 3), |fderiv ℝ χ y (EuclideanSpace.single c 1)| ≤ C₀ / δ) :
    DCProp U x₀ R (36 * (1 + C₀)) 0 := by
  intro r δ v hr hδ hrδ hv
  obtain ⟨χ, hχ, hχ1, hone, hsupp, hM⟩ := hcut r δ hr hδ
  have hS : closedBall x₀ (r + δ) ⊆ U := (closedBall_subset_closedBall hrδ).trans hR
  have key := interior_divCurl hU hv hχ (isCompact_closedBall x₀ (r + δ)) hS hsupp isOpen_ball
    (closedBall_subset_ball (by linarith : r < r + δ / 2)) measurableSet_closedBall hone hχ1 hM
  have hmin1 : min r R = r := min_eq_left (by linarith)
  have hmin2 : min (r + δ) R = r + δ := min_eq_left hrδ
  simp only [sobN_zero, l2N, hmin1, hmin2]
  simp only [divergence, partialDeriv] at key
  have hb := sqrt_bound
    (fun a b => ∫ y in closedBall x₀ r, (fderiv ℝ v y (EuclideanSpace.single b 1) a) ^ 2)
    (fun a b => ∫ y in closedBall x₀ (r + δ), (fderiv ℝ v y (EuclideanSpace.single b 1) a -
      fderiv ℝ v y (EuclideanSpace.single a 1) b) ^ 2)
    (∫ y in closedBall x₀ (r + δ), (∑ a : Fin 3, fderiv ℝ v y (EuclideanSpace.single a 1) a) ^ 2)
    (fun a => ∫ y in closedBall x₀ (r + δ), v y a ^ 2) (C₀ / δ)
    (fun a b => integral_nonneg fun y => sq_nonneg _)
    (fun a b => integral_nonneg fun y => sq_nonneg _) (integral_nonneg fun y => sq_nonneg _)
    (fun a => integral_nonneg fun y => sq_nonneg _) (by positivity) key
  refine hb.trans ?_
  set A := Real.sqrt (∫ y in closedBall x₀ (r + δ),
    (∑ a : Fin 3, fderiv ℝ v y (EuclideanSpace.single a 1) a) ^ 2)
  set Bs := ∑ a : Fin 3, ∑ b : Fin 3, Real.sqrt (∫ y in closedBall x₀ (r + δ),
    (fderiv ℝ v y (EuclideanSpace.single b 1) a - fderiv ℝ v y (EuclideanSpace.single a 1) b) ^ 2)
  set Vs := ∑ a : Fin 3, Real.sqrt (∫ y in closedBall x₀ (r + δ), v y a ^ 2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hBs : 0 ≤ Bs := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Real.sqrt_nonneg _
  have hVs : 0 ≤ Vs := Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _
  have ht : 0 ≤ δ⁻¹ := inv_nonneg.2 hδ.le
  rw [div_eq_mul_inv]
  nlinarith [mul_nonneg hC₀ (add_nonneg hA hBs), mul_nonneg ht hVs,
    mul_nonneg (mul_nonneg hC₀ ht) hVs]

private theorem divCurl_succ (hU : IsOpen U) (hR : closedBall x₀ R ⊆ U) {K : ℝ} (k : ℕ)
    (ih : DCProp U x₀ R K k) : DCProp U x₀ R K (k + 1) := by
  intro r δ v hr hδ hrδ hv
  have hv1 : ∀ c : Fin 3, ContDiffOn ℝ ∞ (fun z => fderiv ℝ v z (EuclideanSpace.single c 1)) U :=
    fun c => (hv.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have IH0 := ih r δ v hr hδ hrδ hv
  have I0 := ih r δ _ hr hδ hrδ (hv1 0)
  have I1 := ih r δ _ hr hδ hrδ (hv1 1)
  have I2 := ih r δ _ hr hδ hrδ (hv1 2)
  have hX : ∀ a b c : Fin 3, sobN x₀ R k r
      (fun y => fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single b 1) a) y
        (EuclideanSpace.single c 1)) =
      sobN x₀ R k r (fun y => fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single c 1)) y
        (EuclideanSpace.single b 1) a) := fun a b c =>
    (sobN_congr hU hR k r (eqOn_E1 hU hv a b c)).symm
  have hDv : ∀ c : Fin 3, sobN x₀ R k (r + δ)
      (fun y => fderiv ℝ (fun y => ∑ a : Fin 3, fderiv ℝ v y (EuclideanSpace.single a 1) a) y
        (EuclideanSpace.single c 1)) =
      sobN x₀ R k (r + δ) (fun y => ∑ a : Fin 3,
        fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single c 1)) y
          (EuclideanSpace.single a 1) a) := fun c =>
    (sobN_congr hU hR k (r + δ) (eqOn_E2 hU hv c)).symm
  have hCu : ∀ a b c : Fin 3, sobN x₀ R k (r + δ)
      (fun y => fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single b 1) a -
        fderiv ℝ v y (EuclideanSpace.single a 1) b) y (EuclideanSpace.single c 1)) =
      sobN x₀ R k (r + δ) (fun y =>
        fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single c 1)) y
          (EuclideanSpace.single b 1) a -
        fderiv ℝ (fun z => fderiv ℝ v z (EuclideanSpace.single c 1)) y
          (EuclideanSpace.single a 1) b) := fun a b c =>
    (sobN_congr hU hR k (r + δ) (eqOn_E3 hU hv a b c)).symm
  have hVu : ∀ a c : Fin 3, sobN x₀ R k (r + δ)
      (fun y => fderiv ℝ (fun y => v y a) y (EuclideanSpace.single c 1)) =
      sobN x₀ R k (r + δ) (fun y => fderiv ℝ v y (EuclideanSpace.single c 1) a) := fun a c =>
    (sobN_congr hU hR k (r + δ) (eqOn_E4 hU hv a c)).symm
  simp only [sobN_succ]
  simp only [hX, hDv, hCu, hVu]
  simp only [Fin.sum_univ_three] at IH0 I0 I1 I2 ⊢
  linarith

end DivCurl

/-! ### Products: the Leibniz rule in the recursive scale -/

theorem sobN_le_succ (x₀ : E3) (R : ℝ) (k : ℕ) (r : ℝ) (f : E3 → ℝ) :
    sobN x₀ R k r f ≤ sobN x₀ R (k + 1) r f := by
  rw [sobN_succ]
  have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) =>
    sobN_nonneg x₀ R k r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1))
  linarith

theorem sobN_le_of_le (x₀ : E3) (R : ℝ) {k l : ℕ} (h : k ≤ l) (r : ℝ) (f : E3 → ℝ) :
    sobN x₀ R k r f ≤ sobN x₀ R l r f :=
  monotone_nat_of_le_succ (fun k => sobN_le_succ x₀ R k r f) h

/-- The `C^k` scale on `closedBall x₀ (min r R)`, built like `sobN` from the supremum of `|f|`. -/
private noncomputable def supN (x₀ : E3) (R : ℝ) : ℕ → ℝ → (E3 → ℝ) → ℝ
  | 0 => fun r f => sSup ((fun y => |f y|) '' closedBall x₀ (min r R))
  | k + 1 => fun r f => supN x₀ R k r f +
      ∑ c : Fin 3, supN x₀ R k r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1))

private theorem supN_zero' (x₀ : E3) (R r : ℝ) (f : E3 → ℝ) :
    supN x₀ R 0 r f = sSup ((fun y => |f y|) '' closedBall x₀ (min r R)) := rfl

private theorem supN_succ' (x₀ : E3) (R : ℝ) (k : ℕ) (r : ℝ) (f : E3 → ℝ) :
    supN x₀ R (k + 1) r f = supN x₀ R k r f +
      ∑ c : Fin 3, supN x₀ R k r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) := rfl

private theorem supN_nonneg (x₀ : E3) (R : ℝ) (k : ℕ) (r : ℝ) (f : E3 → ℝ) :
    0 ≤ supN x₀ R k r f := by
  induction k generalizing f with
  | zero =>
    rw [supN_zero']
    exact Real.sSup_nonneg fun t ⟨y, _, hy⟩ => hy ▸ abs_nonneg _
  | succ k ih => exact add_nonneg (ih f) (Finset.sum_nonneg fun c _ => ih _)

section Products

variable {U : Set E3} {x₀ : E3} {R : ℝ}

private theorem le_supN_zero (hR : closedBall x₀ R ⊆ U) {f : E3 → ℝ} (hf : ContinuousOn f U)
    (r : ℝ) {y : E3} (hy : y ∈ closedBall x₀ (min r R)) : |f y| ≤ supN x₀ R 0 r f := by
  rw [supN_zero']
  exact le_csSup ((isCompact_closedBall x₀ (min r R)).bddAbove_image
    ((hf.mono (ball_sub hR r)).abs)) (mem_image_of_mem _ hy)

private theorem l2N_mul_le (hR : closedBall x₀ R ⊆ U) {f g : E3 → ℝ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (r : ℝ) :
    l2N x₀ R r (f * g) ≤ supN x₀ R 0 r f * l2N x₀ R r g := by
  set S := supN x₀ R 0 r f with hSdef
  have hS : 0 ≤ S := supN_nonneg x₀ R 0 r f
  unfold l2N
  have hfg : ContinuousOn (f * g) U := hf.mul hg
  have hint : ∫ y in closedBall x₀ (min r R), (f * g) y ^ 2 ≤
      ∫ y in closedBall x₀ (min r R), S ^ 2 * g y ^ 2 := by
    refine setIntegral_mono_on (intOn_sq hR hfg r) ((intOn_sq hR hg r).const_mul (S ^ 2))
      measurableSet_closedBall fun y hy => ?_
    have h1 := le_supN_zero hR hf r hy
    have h2 : f y ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    simp only [Pi.mul_apply, mul_pow]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  rw [integral_const_mul] at hint
  calc Real.sqrt (∫ y in closedBall x₀ (min r R), (f * g) y ^ 2)
      ≤ Real.sqrt (S ^ 2 * ∫ y in closedBall x₀ (min r R), g y ^ 2) := Real.sqrt_le_sqrt hint
    _ = S * Real.sqrt (∫ y in closedBall x₀ (min r R), g y ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS]

/-- The product rule `∂_c (f g) = ∂_c f · g + f · ∂_c g` on `U`. -/
private theorem eqOn_mul_deriv (hU : IsOpen U) {f g : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (c : Fin 3) :
    EqOn (fun y => fderiv ℝ (f * g) y (EuclideanSpace.single c 1))
      ((fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) * g +
        f * (fun y => fderiv ℝ g y (EuclideanSpace.single c 1))) U := fun y hy => by
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [fderiv_mul (diffAt hU hf hy) (diffAt hU hg hy)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem sobN_deriv_mul_le (hU : IsOpen U) (hR : closedBall x₀ R ⊆ U) (n : ℕ) (r : ℝ)
    {f g : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (c : Fin 3) :
    sobN x₀ R n r (fun y => fderiv ℝ (f * g) y (EuclideanSpace.single c 1)) ≤
      sobN x₀ R n r ((fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) * g) +
        sobN x₀ R n r (f * (fun y => fderiv ℝ g y (EuclideanSpace.single c 1))) := by
  rw [sobN_congr hU hR n r (eqOn_mul_deriv hU hf hg c)]
  have hFg : ContDiffOn ℝ ∞ ((fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) * g) U :=
    (cdo_deriv hU hf c).mul hg
  have hfG : ContDiffOn ℝ ∞ (f * (fun y => fderiv ℝ g y (EuclideanSpace.single c 1))) U :=
    hf.mul (cdo_deriv hU hg c)
  exact sobN_add hU hR n r hFg hfG

/-- All derivatives on `g`: `N_n(f g) ≤ 3ⁿ ‖f‖_{Cⁿ} N_n g`. -/
private theorem sobN_mul_crude (hU : IsOpen U) (hR : closedBall x₀ R ⊆ U) (r : ℝ) (n : ℕ) :
    ∀ f g : E3 → ℝ, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      sobN x₀ R n r (f * g) ≤ 3 ^ n * (supN x₀ R n r f * sobN x₀ R n r g) := by
  induction n with
  | zero =>
    intro f g hf hg
    have h := l2N_mul_le hR hf.continuousOn hg.continuousOn r
    simpa only [sobN_zero, pow_zero, one_mul] using h
  | succ n ih =>
    intro f g hf hg
    have hd : ∀ c : Fin 3,
        sobN x₀ R n r (fun y => fderiv ℝ (f * g) y (EuclideanSpace.single c 1)) ≤
          3 ^ n * (supN x₀ R n r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) *
            sobN x₀ R n r g) +
          3 ^ n * (supN x₀ R n r f *
            sobN x₀ R n r (fun y => fderiv ℝ g y (EuclideanSpace.single c 1))) := fun c =>
      (sobN_deriv_mul_le hU hR n r hf hg c).trans
        (add_le_add (ih _ _ (cdo_deriv hU hf c) hg) (ih _ _ hf (cdo_deriv hU hg c)))
    have hsum : ∑ c : Fin 3,
        sobN x₀ R n r (fun y => fderiv ℝ (f * g) y (EuclideanSpace.single c 1)) ≤
          3 ^ n * ((∑ c : Fin 3,
            supN x₀ R n r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1))) *
              sobN x₀ R n r g) +
          3 ^ n * (supN x₀ R n r f * ∑ c : Fin 3,
            sobN x₀ R n r (fun y => fderiv ℝ g y (EuclideanSpace.single c 1))) := by
      refine (Finset.sum_le_sum fun c _ => hd c).trans (le_of_eq ?_)
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    have h0 := ih f g hf hg
    have hSf := supN_nonneg x₀ R n r f
    have hSF : 0 ≤ ∑ c : Fin 3,
        supN x₀ R n r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) :=
      Finset.sum_nonneg fun c _ => supN_nonneg x₀ R n r _
    have hNg := sobN_nonneg x₀ R n r g
    have hNG : 0 ≤ ∑ c : Fin 3,
        sobN x₀ R n r (fun y => fderiv ℝ g y (EuclideanSpace.single c 1)) :=
      Finset.sum_nonneg fun c _ => sobN_nonneg x₀ R n r _
    have h3 : (0 : ℝ) ≤ 3 ^ n := by positivity
    have q1 := mul_nonneg h3 (mul_nonneg hSf hNg)
    have q2 := mul_nonneg h3 (mul_nonneg hSF hNg)
    have q3 := mul_nonneg h3 (mul_nonneg hSf hNG)
    have q4 := mul_nonneg h3 (mul_nonneg hSF hNG)
    rw [sobN_succ x₀ R n r (f * g), supN_succ' x₀ R n r f, sobN_succ x₀ R n r g, pow_succ]
    linarith

/-- The Leibniz estimate with the derivatives split: `a` orders of supremum on `f`, `b` on `g`,
`a + b = n`. -/
private theorem sobN_mul_split (hU : IsOpen U) (hR : closedBall x₀ R ⊆ U) (r : ℝ) (n : ℕ) :
    ∀ a b : ℕ, a + b = n → ∀ f g : E3 → ℝ, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      sobN x₀ R n r (f * g) ≤
        3 ^ n * (supN x₀ R a r f * sobN x₀ R n r g + sobN x₀ R n r f * supN x₀ R b r g) := by
  induction n with
  | zero =>
    intro a b hab f g hf hg
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    have h := l2N_mul_le hR hf.continuousOn hg.continuousOn r
    have h2 := mul_nonneg (sobN_nonneg x₀ R 0 r f) (supN_nonneg x₀ R 0 r g)
    simp only [sobN_zero, pow_zero, one_mul] at h h2 ⊢
    linarith
  | succ n ih =>
    intro a b hab f g hf hg
    have h3 : (0 : ℝ) ≤ 3 ^ (n + 1) := by positivity
    have hNf := sobN_nonneg x₀ R (n + 1) r f
    have hNg := sobN_nonneg x₀ R (n + 1) r g
    rcases a with _ | a'
    · obtain rfl : b = n + 1 := by omega
      have h := sobN_mul_crude hU hR r (n + 1) g f hg hf
      rw [mul_comm g f] at h
      have hS := mul_nonneg h3 (mul_nonneg (supN_nonneg x₀ R 0 r f) hNg)
      linarith
    rcases b with _ | b'
    · obtain rfl : a' = n := by omega
      have h := sobN_mul_crude hU hR r (a' + 1) f g hf hg
      have hS := mul_nonneg h3 (mul_nonneg hNf (supN_nonneg x₀ R 0 r g))
      linarith
    have hab1 : a' + (b' + 1) = n := by omega
    have hab2 : a' + 1 + b' = n := by omega
    have h0 := ih a' (b' + 1) hab1 f g hf hg
    have hd : ∀ c : Fin 3,
        sobN x₀ R n r (fun y => fderiv ℝ (f * g) y (EuclideanSpace.single c 1)) ≤
          3 ^ n * (supN x₀ R a' r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) *
              sobN x₀ R n r g +
            sobN x₀ R n r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) *
              supN x₀ R (b' + 1) r g) +
          3 ^ n * (supN x₀ R (a' + 1) r f *
              sobN x₀ R n r (fun y => fderiv ℝ g y (EuclideanSpace.single c 1)) +
            sobN x₀ R n r f *
              supN x₀ R b' r (fun y => fderiv ℝ g y (EuclideanSpace.single c 1))) := fun c =>
      (sobN_deriv_mul_le hU hR n r hf hg c).trans
        (add_le_add (ih a' (b' + 1) hab1 _ _ (cdo_deriv hU hf c) hg)
          (ih (a' + 1) b' hab2 _ _ hf (cdo_deriv hU hg c)))
    have hsum : ∑ c : Fin 3,
        sobN x₀ R n r (fun y => fderiv ℝ (f * g) y (EuclideanSpace.single c 1)) ≤
          3 ^ n * ((∑ c : Fin 3,
              supN x₀ R a' r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1))) *
              sobN x₀ R n r g +
            (∑ c : Fin 3, sobN x₀ R n r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1))) *
              supN x₀ R (b' + 1) r g) +
          3 ^ n * (supN x₀ R (a' + 1) r f *
              (∑ c : Fin 3, sobN x₀ R n r (fun y => fderiv ℝ g y (EuclideanSpace.single c 1))) +
            sobN x₀ R n r f *
              ∑ c : Fin 3, supN x₀ R b' r (fun y => fderiv ℝ g y (EuclideanSpace.single c 1))) := by
      refine (Finset.sum_le_sum fun c _ => hd c).trans (le_of_eq ?_)
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    have hSa' := supN_nonneg x₀ R a' r f
    have hSF : 0 ≤ ∑ c : Fin 3,
        supN x₀ R a' r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) :=
      Finset.sum_nonneg fun c _ => supN_nonneg x₀ R a' r _
    have hTb' := supN_nonneg x₀ R b' r g
    have hTG : 0 ≤ ∑ c : Fin 3,
        supN x₀ R b' r (fun y => fderiv ℝ g y (EuclideanSpace.single c 1)) :=
      Finset.sum_nonneg fun c _ => supN_nonneg x₀ R b' r _
    have hNf0 := sobN_nonneg x₀ R n r f
    have hNF : 0 ≤ ∑ c : Fin 3,
        sobN x₀ R n r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) :=
      Finset.sum_nonneg fun c _ => sobN_nonneg x₀ R n r _
    have hNg0 := sobN_nonneg x₀ R n r g
    have hNG : 0 ≤ ∑ c : Fin 3,
        sobN x₀ R n r (fun y => fderiv ℝ g y (EuclideanSpace.single c 1)) :=
      Finset.sum_nonneg fun c _ => sobN_nonneg x₀ R n r _
    have h3n : (0 : ℝ) ≤ 3 ^ n := by positivity
    rw [supN_succ' x₀ R a' r f, supN_succ' x₀ R b' r g] at hsum
    rw [supN_succ' x₀ R b' r g] at h0
    rw [sobN_succ x₀ R n r (f * g), supN_succ' x₀ R a' r f, supN_succ' x₀ R b' r g,
      sobN_succ x₀ R n r f, sobN_succ x₀ R n r g, pow_succ]
    have p1 := mul_nonneg h3n (mul_nonneg (add_nonneg hSa' hSF) (add_nonneg hNg0 hNG))
    have p2 := mul_nonneg h3n (mul_nonneg (add_nonneg hNf0 hNF) (add_nonneg hTb' hTG))
    have p3 := mul_nonneg h3n (mul_nonneg hNF (add_nonneg hTb' hTG))
    have p4 := mul_nonneg h3n (mul_nonneg hNf0 hTb')
    linarith

end Products

/-! ### The classical Sobolev input and the assembly -/

/-- **Sobolev embedding** `H²(B_r) ⊂ C⁰(B_r)` on balls in `ℝ³`, uniformly for `r ∈ [R/2, R]`,
from `ball_sup_le` (`QS/Lib/MagneticTimeEmbedding.lean`) and `|B_r| ≥ |B_{R/2}|`. -/
theorem sobN_sup_ball {U : Set E3} {x₀ : E3} {R : ℝ} (hU : IsOpen U) (hR0 : 0 < R)
    (hR : closedBall x₀ R ⊆ U) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℝ) (f : E3 → ℝ), R / 2 ≤ r → r ≤ R →
      ContDiffOn ℝ ∞ f U → ∀ y ∈ closedBall x₀ r, |f y| ≤ K * sobN x₀ R 2 r f := by
  have hV₀pos : 0 < volume.real (closedBall x₀ (R / 2)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume x₀ (by positivity)).ne'
      measure_closedBall_lt_top.ne
  have hsq0 : 0 < Real.sqrt (volume.real (closedBall x₀ (R / 2))) := Real.sqrt_pos.2 hV₀pos
  refine ⟨(1 + 2 * R + 8 * R ^ 2) / Real.sqrt (volume.real (closedBall x₀ (R / 2))),
    by positivity, fun r f hr1 hr2 hf y hy => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have hB : closedBall x₀ r ⊆ U := (closedBall_subset_closedBall hr2).trans hR
  have hmain := ball_sup_le hU hf hB hy
  have hVV : volume.real (closedBall x₀ (R / 2)) ≤ volume.real (closedBall x₀ r) :=
    measureReal_mono (closedBall_subset_closedBall hr1) measure_closedBall_lt_top.ne
  have hVpos : 0 < volume.real (closedBall x₀ r) := lt_of_lt_of_le hV₀pos hVV
  have hsqV : 0 < Real.sqrt (volume.real (closedBall x₀ r)) := Real.sqrt_pos.2 hVpos
  have hsq : Real.sqrt (volume.real (closedBall x₀ (R / 2))) ≤
      Real.sqrt (volume.real (closedBall x₀ r)) := Real.sqrt_le_sqrt hVV
  have e : sobN x₀ R 2 r f =
      (l2N x₀ R r f + ∑ c : Fin 3, l2N x₀ R r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1))) +
      ∑ c : Fin 3, (l2N x₀ R r (fun y => fderiv ℝ f y (EuclideanSpace.single c 1)) +
        ∑ d : Fin 3, l2N x₀ R r (fun y => fderiv ℝ (fun y => fderiv ℝ f y
          (EuclideanSpace.single c 1)) y (EuclideanSpace.single d 1))) := rfl
  rw [Finset.sum_add_distrib] at e
  simp only [l2N, min_eq_left hr2] at e
  generalize hA : Real.sqrt (∫ z in closedBall x₀ r, f z ^ 2) = A at hmain e
  generalize hBs : ∑ c : Fin 3, Real.sqrt (∫ z in closedBall x₀ r,
    fderiv ℝ f z (EuclideanSpace.single c 1) ^ 2) = Bs at hmain e
  generalize hCs : ∑ c : Fin 3, ∑ d : Fin 3, Real.sqrt (∫ z in closedBall x₀ r,
    fderiv ℝ (fun v => fderiv ℝ f v (EuclideanSpace.single c 1)) z
      (EuclideanSpace.single d 1) ^ 2) = Cs at hmain e
  have hA0 : 0 ≤ A := hA ▸ Real.sqrt_nonneg _
  have hB0 : 0 ≤ Bs := hBs ▸ Finset.sum_nonneg fun c _ => Real.sqrt_nonneg _
  have hC0 : 0 ≤ Cs := hCs ▸ Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun d _ => Real.sqrt_nonneg _
  set W := Real.sqrt (volume.real (closedBall x₀ r)) with hW
  have hVsq : volume.real (closedBall x₀ r) = W * W := (Real.mul_self_sqrt hVpos.le).symm
  have h1 : W * |f y| ≤ A + 2 * r * Bs + 8 * r ^ 2 * Cs := by
    have h : W * (W * |f y|) ≤ W * (A + 2 * r * Bs + 8 * r ^ 2 * Cs) := by
      rw [← mul_assoc, ← hVsq]
      exact hmain
    exact le_of_mul_le_mul_left h hsqV
  have h2 : A + 2 * r * Bs + 8 * r ^ 2 * Cs ≤ (1 + 2 * R + 8 * R ^ 2) * sobN x₀ R 2 r f := by
    rw [e]
    have p1 : r * Bs ≤ R * Bs := mul_le_mul_of_nonneg_right hr2 hB0
    have p2 : r ^ 2 * Cs ≤ R ^ 2 * Cs :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr2 2) hC0
    have p3 : 0 ≤ r * Bs := mul_nonneg hr0 hB0
    have p4 : 0 ≤ R * A := mul_nonneg hR0.le hA0
    have p5 : 0 ≤ R * Cs := mul_nonneg hR0.le hC0
    have p6 : 0 ≤ R ^ 2 * A := mul_nonneg (sq_nonneg R) hA0
    have p7 : 0 ≤ R ^ 2 * Bs := mul_nonneg (sq_nonneg R) hB0
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hsq0]
  calc |f y| * Real.sqrt (volume.real (closedBall x₀ (R / 2))) ≤ |f y| * W :=
        mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = W * |f y| := mul_comm _ _
    _ ≤ _ := h1.trans h2

private theorem supN_le_sobN {U : Set E3} {x₀ : E3} {R : ℝ} (hU : IsOpen U) {K : ℝ}
    (hsb : ∀ (r : ℝ) (f : E3 → ℝ), R / 2 ≤ r → r ≤ R → ContDiffOn ℝ ∞ f U →
      ∀ y ∈ closedBall x₀ r, |f y| ≤ K * sobN x₀ R 2 r f)
    {r : ℝ} (hr1 : R / 2 ≤ r) (hr2 : r ≤ R) (hr0 : 0 ≤ r) (j : ℕ) :
    ∀ f : E3 → ℝ, ContDiffOn ℝ ∞ f U → supN x₀ R j r f ≤ K * sobN x₀ R (j + 2) r f := by
  induction j with
  | zero =>
    intro f hf
    rw [supN_zero', min_eq_left hr2]
    refine csSup_le ((nonempty_closedBall.2 hr0).image _) ?_
    rintro t ⟨y, hy, rfl⟩
    exact hsb r f hr1 hr2 hf y hy
  | succ j ih =>
    intro f hf
    rw [supN_succ', show j + 1 + 2 = (j + 2) + 1 from rfl, sobN_succ, mul_add, Finset.mul_sum]
    exact add_le_add (ih f hf) (Finset.sum_le_sum fun c _ => ih _ (cdo_deriv hU hf c))

/-- `H⁶(B_{R/2}) ⊂ L^∞`, from `sobN_sup_ball`. -/
theorem sobN_sup {U : Set E3} {x₀ : E3} {R : ℝ} (hU : IsOpen U) (hR0 : 0 < R)
    (hR : closedBall x₀ R ⊆ U) : ∃ K : ℝ, 0 ≤ K ∧ ∀ f : E3 → ℝ, ContDiffOn ℝ ∞ f U →
      ∀ y ∈ ball x₀ (R / 2), |f y| ≤ K * sobN x₀ R 6 (R / 2) f := by
  obtain ⟨K, hK, hsb⟩ := sobN_sup_ball hU hR0 hR
  refine ⟨K, hK, fun f hf y hy => ?_⟩
  have h := hsb (R / 2) f le_rfl (by linarith) hf y (ball_subset_closedBall hy)
  exact h.trans (mul_le_mul_of_nonneg_left (sobN_le_of_le x₀ R (by norm_num) _ f) hK)

/-- **Algebra property**: `H⁶(B_r)` is an algebra, uniformly for `r ∈ [R/2, R]` (Leibniz rule and
`sobN_sup_ball` for the factor carrying at most three derivatives). -/
theorem sobN_mul {U : Set E3} {x₀ : E3} {R : ℝ} (hU : IsOpen U) (hR0 : 0 < R)
    (hR : closedBall x₀ R ⊆ U) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℝ) (f g : E3 → ℝ), R / 2 ≤ r → r ≤ R →
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      sobN x₀ R 6 r (f * g) ≤ K * sobN x₀ R 6 r f * sobN x₀ R 6 r g := by
  obtain ⟨K, hK, hsb⟩ := sobN_sup_ball hU hR0 hR
  refine ⟨3 ^ 6 * (2 * K), by positivity, fun r f g hr1 hr2 hf hg => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have h := sobN_mul_split hU hR r 6 3 3 rfl f g hf hg
  have hNf := sobN_nonneg x₀ R 6 r f
  have hNg := sobN_nonneg x₀ R 6 r g
  have a1 : supN x₀ R 3 r f ≤ K * sobN x₀ R 6 r f :=
    (supN_le_sobN hU hsb hr1 hr2 hr0 3 f hf).trans
      (mul_le_mul_of_nonneg_left (sobN_le_succ x₀ R 5 r f) hK)
  have a2 : supN x₀ R 3 r g ≤ K * sobN x₀ R 6 r g :=
    (supN_le_sobN hU hsb hr1 hr2 hr0 3 g hg).trans
      (mul_le_mul_of_nonneg_left (sobN_le_succ x₀ R 5 r g) hK)
  calc sobN x₀ R 6 r (f * g)
      ≤ 3 ^ 6 * (supN x₀ R 3 r f * sobN x₀ R 6 r g + sobN x₀ R 6 r f * supN x₀ R 3 r g) := h
    _ ≤ 3 ^ 6 * (K * sobN x₀ R 6 r f * sobN x₀ R 6 r g +
        sobN x₀ R 6 r f * (K * sobN x₀ R 6 r g)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right a1 hNg)
        (mul_le_mul_of_nonneg_left a2 hNf)) (by norm_num)
    _ = 3 ^ 6 * (2 * K) * sobN x₀ R 6 r f * sobN x₀ R 6 r g := by ring

/-- The norm estimates for `MagneticTimeAnalytic`, from the Sobolev scale `sobN · · 6`. -/
theorem exists_normScale {U : Set E3} (hU : IsOpen U) {x₀ : E3} (hx₀ : x₀ ∈ U) :
    ∃ R K : ℝ, ∃ N : ℝ → (E3 → ℝ) → ℝ, 0 < R ∧ 0 ≤ K ∧ NormScale U x₀ R K N := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set R := ε / 2 with hRdef
  have hR0 : 0 < R := by positivity
  have hR : closedBall x₀ R ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨Km, hKm, hmul⟩ := sobN_mul hU hR0 hR
  obtain ⟨Ks, hKs, hsup⟩ := sobN_sup hU hR0 hR
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff
  set Kd := 36 * (1 + C₀) with hKd
  have hdc : ∀ k, DCProp U x₀ R Kd k := by
    intro k
    induction k with
    | zero => exact divCurl_zero hU hR hC₀ (hcut x₀)
    | succ k ih => exact divCurl_succ hU hR k ih
  set K := max (max Km Ks) Kd with hK
  have hKm' : Km ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKs' : Ks ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKd' : Kd ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := hKm.trans hKm'
  refine ⟨R, K, sobN x₀ R 6, hR0, hK0, ?_⟩
  exact {
    nonneg := fun r f => sobN_nonneg x₀ R 6 r f
    congr := fun r f g h => sobN_congr hU hR 6 r h
    mono := fun r r' f _ hrr _ hf => sobN_mono hU hR 6 hrr hf
    add := fun r f g hf hg => sobN_add hU hR 6 r hf hg
    smul := fun r c f hf => (sobN_smul hU hR 6 r c hf).le
    mul := fun r f g hr1 hr2 hf hg => (hmul r f g hr1 hr2 hf hg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKm'
        (sobN_nonneg x₀ R 6 r f)) (sobN_nonneg x₀ R 6 r g))
    sup := fun f hf y hy => (hsup f hf y hy).trans
      (mul_le_mul_of_nonneg_right hKs' (sobN_nonneg x₀ R 6 _ f))
    divCurl := fun r δ v hr hδ hrδ hv => by
      refine (hdc 6 r δ v (by linarith) hδ hrδ hv).trans ?_
      refine mul_le_mul_of_nonneg_right hKd' ?_
      have h1 := sobN_nonneg x₀ R 6 (r + δ)
        (fun y => ∑ a : Fin 3, fderiv ℝ v y (EuclideanSpace.single a 1) a)
      have h2 : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, sobN x₀ R 6 (r + δ)
          (fun y => fderiv ℝ v y (EuclideanSpace.single b 1) a -
            fderiv ℝ v y (EuclideanSpace.single a 1) b) :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sobN_nonneg x₀ R 6 _ _
      have h3 : 0 ≤ δ⁻¹ * ∑ a : Fin 3, sobN x₀ R 6 (r + δ) (fun y => v y a) :=
        mul_nonneg (inv_nonneg.2 hδ.le) (Finset.sum_nonneg fun a _ => sobN_nonneg x₀ R 6 _ _)
      linarith }

end QS.MagneticTime
