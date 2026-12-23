module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The `L²` div–curl identity on `ℝ³`, the elliptic input of the `divCurl` field of
`NormScale` (`QS/Lib/MagneticTimeNorms.lean`):

for a `C²` vector field `w` with compact support,
`Σ_{a,b} ‖∂_b w_a‖₂² = ‖div w‖₂² + ½ Σ_{a,b} ‖∂_b w_a − ∂_a w_b‖₂²` (`integral_divCurl`).

It rests on `∫ ∂_u f ∂_v g = ∫ ∂_v f ∂_u g` (`integral_fderiv_mul_fderiv_swap`, two
integrations by parts and the symmetry of `D²g`). With `w = χ ∂^β v` for a cutoff `χ` this
gives the interior estimate of `NormScale.divCurl` with one power of `δ⁻¹`. -/

public section

namespace QS.MagneticTime

open MeasureTheory
open scoped ContDiff

private theorem integral_fderiv_mul_eq {f g : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (u v : E3) :
    ∫ x, fderiv ℝ f x u * fderiv ℝ g x v =
      -∫ x, f x * fderiv ℝ (fderiv ℝ g) x u v := by
  have hG : ContDiff ℝ 1 (fun y => fderiv ℝ g y v) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hf1 : ContDiff ℝ 1 (fun y => fderiv ℝ f y u) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hGd : ∀ x, fderiv ℝ (fun y => fderiv ℝ g y v) x u = fderiv ℝ (fderiv ℝ g) x u v := by
    intro x
    have h2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
    rw [fderiv_clm_apply h2 (differentiableAt_const v)]
    simp
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f)
    (g := fun y => fderiv ℝ g y v) (v := u) ?_ ?_ ?_ ?_ ?_
  · simp only [hGd] at h
    rw [h, neg_neg]
  · exact (hf1.continuous.mul hG.continuous).integrable_of_hasCompactSupport
      ((hfc.fderiv_apply (𝕜 := ℝ) u).mul_right)
  · have hc : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ g y v) x u) :=
      (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hf.continuous.mul hc).integrable_of_hasCompactSupport hfc.mul_right
  · exact (hf.continuous.mul hG.continuous).integrable_of_hasCompactSupport hfc.mul_right
  · exact fun x _ => (hf.differentiable (by norm_num)) x
  · exact fun x _ => (hG.differentiable (by norm_num)) x

/-- `∫ ∂_u f ∂_v g = ∫ ∂_v f ∂_u g` for `C²` functions with compact support. -/
theorem integral_fderiv_mul_fderiv_swap {f g : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (u v : E3) :
    ∫ x, fderiv ℝ f x u * fderiv ℝ g x v = ∫ x, fderiv ℝ f x v * fderiv ℝ g x u := by
  rw [integral_fderiv_mul_eq hf hg hfc u v, integral_fderiv_mul_eq hf hg hfc v u]
  congr 2
  funext x
  rw [(hg.contDiffAt.isSymmSndFDerivAt (by simp)) u v]

/-- The partial derivative `∂_b w_a`. -/
private noncomputable def pd (w : E3 → E3) (a b : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ w x (EuclideanSpace.single b 1) a

private theorem pd_eq {w : E3 → E3} (hw : ContDiff ℝ 2 w) (a : Fin 3) (u : E3) (x : E3) :
    fderiv ℝ w x u a = fderiv ℝ (fun y => w y a) x u := by
  have h := ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).hasFDerivAt).comp x
    ((hw.differentiable (by norm_num)) x).hasFDerivAt
  rw [show (fun y => w y a) = (EuclideanSpace.proj a : E3 →L[ℝ] ℝ) ∘ w from rfl, h.fderiv]
  rfl

private theorem continuous_pd {w : E3 → E3} (hw : ContDiff ℝ 2 w) (a b : Fin 3) :
    Continuous (pd w a b) :=
  (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous.comp
    ((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const)

private theorem hasCompactSupport_pd {w : E3 → E3} (hwc : HasCompactSupport w) (a b : Fin 3) :
    HasCompactSupport (pd w a b) :=
  (hwc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single b 1)).comp_left (g := fun v : E3 => v a)
    (by simp)

private theorem integrable_pd_mul {w : E3 → E3} (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w)
    (a b c d : Fin 3) : Integrable (fun x => pd w a b x * pd w c d x) :=
  ((continuous_pd hw a b).mul (continuous_pd hw c d)).integrable_of_hasCompactSupport
    (hasCompactSupport_pd hwc a b).mul_right

/-- **The `L²` div–curl identity** for a `C²` vector field with compact support on `ℝ³`. -/
theorem integral_divCurl {w : E3 → E3} (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) :
    ∑ a : Fin 3, ∑ b : Fin 3, (∫ x, (fderiv ℝ w x (EuclideanSpace.single b 1) a) ^ 2) =
      (∫ x, (∑ a : Fin 3, fderiv ℝ w x (EuclideanSpace.single a 1) a) ^ 2) +
        (1 / 2) * ∑ a : Fin 3, ∑ b : Fin 3, (∫ x, (fderiv ℝ w x (EuclideanSpace.single b 1) a -
          fderiv ℝ w x (EuclideanSpace.single a 1) b) ^ 2) := by
  change ∑ a : Fin 3, ∑ b : Fin 3, (∫ x, (pd w a b x) ^ 2) =
    (∫ x, (∑ a : Fin 3, pd w a a x) ^ 2) +
      (1 / 2) * ∑ a : Fin 3, ∑ b : Fin 3, (∫ x, (pd w a b x - pd w b a x) ^ 2)
  have hint := integrable_pd_mul hw hwc
  have hcomp : ∀ a, ContDiff ℝ 2 (fun y => w y a) := fun a =>
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.comp hw
  have hcompc : ∀ a, HasCompactSupport (fun y => w y a) := fun a =>
    hwc.comp_left (g := fun v : E3 => v a) (by simp)
  -- the swap: `∫ ∂_b w_a ∂_a w_b = ∫ ∂_a w_a ∂_b w_b`
  have hswap : ∀ a b, (∫ x, pd w a b x * pd w b a x) = ∫ x, pd w a a x * pd w b b x := by
    intro a b
    have h := integral_fderiv_mul_fderiv_swap (hcomp a) (hcomp b) (hcompc a)
      (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
    simp only [pd, pd_eq hw]
    exact h
  have hdiv : (∫ x, (∑ a : Fin 3, pd w a a x) ^ 2) =
      ∑ a : Fin 3, ∑ b : Fin 3, (∫ x, pd w a b x * pd w b a x) := by
    have e : ∀ x, (∑ a : Fin 3, pd w a a x) ^ 2 =
        ∑ a : Fin 3, ∑ b : Fin 3, pd w a a x * pd w b b x :=
      fun x => by rw [sq, Finset.sum_mul_sum]
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a a b b]
    exact Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun b _ => hint a a b b).trans
      (Finset.sum_congr rfl fun b _ => (hswap a b).symm)
  have hsq : ∀ a b, (∫ x, (pd w a b x - pd w b a x) ^ 2) =
      (∫ x, pd w a b x ^ 2) + (∫ x, pd w b a x ^ 2) - 2 * ∫ x, pd w a b x * pd w b a x := by
    intro a b
    have e : ∀ x, (pd w a b x - pd w b a x) ^ 2 =
        (pd w a b x * pd w a b x + pd w b a x * pd w b a x) - 2 * (pd w a b x * pd w b a x) :=
      fun x => by ring
    have h1 : Integrable (fun x => pd w a b x * pd w a b x + pd w b a x * pd w b a x) :=
      (hint a b a b).add (hint b a b a)
    have h2 : Integrable (fun x => 2 * (pd w a b x * pd w b a x)) := (hint a b b a).const_mul 2
    simp only [e]
    rw [integral_sub h1 h2, integral_add (hint a b a b) (hint b a b a), integral_const_mul]
    simp only [sq]
  have hcomm : ∑ a : Fin 3, ∑ b : Fin 3, (∫ x, pd w b a x ^ 2) =
      ∑ a : Fin 3, ∑ b : Fin 3, (∫ x, pd w a b x ^ 2) := Finset.sum_comm
  simp only [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcomm, hdiv]
  ring

private theorem sq_sum3_le (x : Fin 3 → ℝ) : (∑ a, x a) ^ 2 ≤ 3 * ∑ a, x a ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2)]

/-- **Interior `L²` div–curl estimate.** Let `χ` be a smooth cutoff with `|χ| ≤ 1`, `|∂_c χ| ≤ M`,
`χ = 1` on an open `O ⊇ T` and `tsupport χ ⊆ S`, with `S` compact inside the open set `U` on which
`v` is smooth. Then `‖Dv‖²_{L²(T)}` is bounded by `‖div v‖²`, `‖Dv − Dvᵀ‖²` and `M² ‖v‖²` on `S`.
With `M ≈ 1/δ` for nested cubes this is the base case of `NormScale.divCurl`. -/
theorem interior_divCurl {U : Set E3} (hU : IsOpen U) {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U)
    {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) {S T O : Set E3} (hS : IsCompact S) (hSU : S ⊆ U)
    (hχS : tsupport χ ⊆ S) (hO : IsOpen O) (hTO : T ⊆ O) (hT : MeasurableSet T)
    (hχO : ∀ y ∈ O, χ y = 1) {M : ℝ} (hχ1 : ∀ y, |χ y| ≤ 1)
    (hM : ∀ y c, |fderiv ℝ χ y (EuclideanSpace.single c 1)| ≤ M) :
    ∑ a : Fin 3, ∑ b : Fin 3, (∫ y in T, partialDeriv v y b a ^ 2) ≤
      2 * (∫ y in S, divergence v y ^ 2) +
        (3 / 2) * ∑ a : Fin 3, ∑ b : Fin 3,
          (∫ y in S, (partialDeriv v y b a - partialDeriv v y a b) ^ 2) +
        15 * M ^ 2 * ∑ a : Fin 3, (∫ y in S, v y a ^ 2) := by
  have hχc : HasCompactSupport χ := hS.of_isClosed_subset (isClosed_tsupport χ) hχS
  set w : E3 → E3 := fun y => χ y • v y with hw_def
  have hzero : ∀ y, y ∉ tsupport χ → χ y = 0 ∧ fderiv ℝ χ y = 0 ∧ fderiv ℝ w y = 0 := by
    intro y hy
    have h := notMem_tsupport_iff_eventuallyEq.1 hy
    have hw0 : w =ᶠ[nhds y] fun _ => 0 := h.mono fun z hz => by simp [hw_def, hz]
    refine ⟨h.eq_of_nhds, ?_, ?_⟩
    · rw [h.fderiv_eq]
      exact fderiv_const_apply 0
    · rw [hw0.fderiv_eq]
      exact fderiv_const_apply 0
  have hnotU : ∀ y, y ∉ S → y ∉ tsupport χ := fun y hy h => hy (hχS h)
  have hχd : ∀ y, HasFDerivAt χ (fderiv ℝ χ y) y := fun y =>
    (hχ.differentiable (by simp) y).hasFDerivAt
  have hwC : ContDiff ℝ 2 w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact (hχ.contDiffAt.smul (hv.contDiffAt (hU.mem_nhds hy))).of_le (by simp)
    · have hy' : y ∉ tsupport χ := fun h => hy (hSU (hχS h))
      have hw0 : w =ᶠ[nhds y] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 hy').mono fun z hz => by simp [hw_def, hz]
      exact contDiffAt_const.congr_of_eventuallyEq hw0
  have hwc : HasCompactSupport w := hχc.smul_right
  -- the product rule, everywhere
  have hpw : ∀ y a b, fderiv ℝ w y (EuclideanSpace.single b 1) a =
      fderiv ℝ χ y (EuclideanSpace.single b 1) * v y a +
        χ y * partialDeriv v y b a := by
    intro y a b
    by_cases hy : y ∈ U
    · have hvd : HasFDerivAt v (fderiv ℝ v y) y :=
        ((hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      have h : HasFDerivAt w (χ y • fderiv ℝ v y + (fderiv ℝ χ y).smulRight (v y)) y :=
        (hχd y).smul hvd
      rw [h.fderiv]
      simp [partialDeriv]
      ring
    · have hy' : y ∉ tsupport χ := fun h => hy (hSU (hχS h))
      obtain ⟨h1, h2, h3⟩ := hzero y hy'
      rw [h3, h1, h2]
      simp
  -- on `O` the cutoff is `1`
  have hfχ : ∀ y ∈ O, fderiv ℝ χ y = 0 := fun y hy => by
    have h : χ =ᶠ[nhds y] fun _ => 1 := Filter.eventually_of_mem (hO.mem_nhds hy) hχO
    rw [h.fderiv_eq]
    exact fderiv_const_apply 1
  have hintw : ∀ a b c d, Integrable (fun y => fderiv ℝ w y (EuclideanSpace.single b 1) a *
      fderiv ℝ w y (EuclideanSpace.single d 1) c) := integrable_pd_mul hwC hwc
  -- step 1: `T`-integrals of `Dv` are bounded by full integrals of `Dw`
  have hL : ∀ a b, (∫ y in T, partialDeriv v y b a ^ 2) ≤
      ∫ y, (fderiv ℝ w y (EuclideanSpace.single b 1) a) ^ 2 := by
    intro a b
    have heq : (∫ y in T, partialDeriv v y b a ^ 2) =
        ∫ y in T, (fderiv ℝ w y (EuclideanSpace.single b 1) a) ^ 2 := by
      refine setIntegral_congr_fun hT fun y hy => ?_
      have hyO := hTO hy
      simp only [hpw, hfχ y hyO, hχO y hyO]
      simp
    rw [heq]
    refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun y => sq_nonneg _)
    simpa only [sq] using hintw a b a b
  -- continuity on `U` and integrability on `S`
  have hcpd : ∀ a b, ContinuousOn (fun y => partialDeriv v y b a) U := fun a b =>
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
      ((hv.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  have hcv : ∀ a, ContinuousOn (fun y => v y a) U := fun a =>
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous.comp_continuousOn hv.continuousOn
  have hcdiv : ContinuousOn (fun y => divergence v y) U := by
    have : (fun y => divergence v y) = fun y =>
        partialDeriv v y 0 0 + partialDeriv v y 1 1 + partialDeriv v y 2 2 := by
      funext y
      simp [divergence, Fin.sum_univ_three]
    rw [this]
    exact ((hcpd 0 0).add (hcpd 1 1)).add (hcpd 2 2)
  have hiS : ∀ {g : E3 → ℝ}, ContinuousOn g U → IntegrableOn g S := fun hg =>
    (hg.mono hSU).integrableOn_compact hS
  have hS' : MeasurableSet S := hS.measurableSet
  -- step 2: pointwise bounds by indicators of `S`
  have hsqχ : ∀ y, χ y ^ 2 ≤ 1 := fun y => by
    have := hχ1 y
    nlinarith [abs_nonneg (χ y), sq_abs (χ y)]
  have hsqM : ∀ y c, (fderiv ℝ χ y (EuclideanSpace.single c 1)) ^ 2 ≤ M ^ 2 := fun y c => by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hM y c) 2
    rwa [sq_abs] at h
  have hdivb : ∀ y, (∑ a : Fin 3, fderiv ℝ w y (EuclideanSpace.single a 1) a) ^ 2 ≤
      S.indicator (fun y => 2 * divergence v y ^ 2 + 6 * M ^ 2 * ∑ a : Fin 3, v y a ^ 2) y := by
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      simp only [hpw]
      set p := χ y * divergence v y
      set q := ∑ a : Fin 3, fderiv ℝ χ y (EuclideanSpace.single a 1) * v y a
      have hsum : ∑ a : Fin 3, (fderiv ℝ χ y (EuclideanSpace.single a 1) * v y a +
          χ y * partialDeriv v y a a) = q + p := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      rw [hsum]
      have hp : p ^ 2 ≤ divergence v y ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (hsqχ y)
      have hq : q ^ 2 ≤ 3 * (M ^ 2 * ∑ a : Fin 3, v y a ^ 2) := by
        refine (sq_sum3_le _).trans ?_
        rw [show M ^ 2 * ∑ a : Fin 3, v y a ^ 2 = ∑ a : Fin 3, M ^ 2 * v y a ^ 2 from
          Finset.mul_sum _ _ _]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hsqM y a) (sq_nonneg _)
      nlinarith [sq_nonneg (q - p)]
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨_, _, h3⟩ := hzero y (hnotU y hy)
      simp [h3]
  have hcurlb : ∀ y a b, (fderiv ℝ w y (EuclideanSpace.single b 1) a -
      fderiv ℝ w y (EuclideanSpace.single a 1) b) ^ 2 ≤
      S.indicator (fun y => 3 * (partialDeriv v y b a - partialDeriv v y a b) ^ 2 +
        3 * M ^ 2 * (v y a ^ 2 + v y b ^ 2)) y := by
    intro y a b
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      simp only [hpw]
      have e : fderiv ℝ χ y (EuclideanSpace.single b 1) * v y a + χ y * partialDeriv v y b a -
          (fderiv ℝ χ y (EuclideanSpace.single a 1) * v y b + χ y * partialDeriv v y a b) =
          χ y * (partialDeriv v y b a - partialDeriv v y a b) +
            fderiv ℝ χ y (EuclideanSpace.single b 1) * v y a +
            -(fderiv ℝ χ y (EuclideanSpace.single a 1) * v y b) := by ring
      rw [e]
      have h3 : ∀ x₁ x₂ x₃ : ℝ, (x₁ + x₂ + x₃) ^ 2 ≤ 3 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) :=
        fun x₁ x₂ x₃ => by
          nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₂ - x₃), sq_nonneg (x₁ - x₃)]
      refine (h3 _ _ _).trans ?_
      have hp : (χ y * (partialDeriv v y b a - partialDeriv v y a b)) ^ 2 ≤
          (partialDeriv v y b a - partialDeriv v y a b) ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (hsqχ y)
      have hq1 : (fderiv ℝ χ y (EuclideanSpace.single b 1) * v y a) ^ 2 ≤ M ^ 2 * v y a ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hsqM y b) (sq_nonneg _)
      have hq2 : (-(fderiv ℝ χ y (EuclideanSpace.single a 1) * v y b)) ^ 2 ≤
          M ^ 2 * v y b ^ 2 := by
        rw [neg_sq, mul_pow]
        exact mul_le_mul_of_nonneg_right (hsqM y a) (sq_nonneg _)
      nlinarith
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨_, _, h3⟩ := hzero y (hnotU y hy)
      simp [h3]
  -- step 3: integrate the bounds
  have hdivI : (∫ y, (∑ a : Fin 3, fderiv ℝ w y (EuclideanSpace.single a 1) a) ^ 2) ≤
      2 * (∫ y in S, divergence v y ^ 2) + 6 * M ^ 2 * ∑ a : Fin 3, (∫ y in S, v y a ^ 2) := by
    have hint : Integrable (fun y => (∑ a : Fin 3, fderiv ℝ w y (EuclideanSpace.single a 1) a) ^ 2) := by
      have e : (fun y => (∑ a : Fin 3, fderiv ℝ w y (EuclideanSpace.single a 1) a) ^ 2) =
          fun y => ∑ a : Fin 3, ∑ b : Fin 3, fderiv ℝ w y (EuclideanSpace.single a 1) a *
            fderiv ℝ w y (EuclideanSpace.single b 1) b := by
        funext y
        rw [sq, Finset.sum_mul_sum]
      rw [e]
      exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hintw a a b b
    have hG1 : IntegrableOn (fun y => divergence v y ^ 2) S := hiS (hcdiv.pow 2)
    have hG2 : ∀ a, IntegrableOn (fun y => v y a ^ 2) S := fun a => hiS ((hcv a).pow 2)
    have hG3 : IntegrableOn (fun y => 6 * M ^ 2 * ∑ a : Fin 3, v y a ^ 2) S :=
      (integrable_finsetSum _ fun a _ => hG2 a).const_mul (6 * M ^ 2)
    have hG4 : IntegrableOn (fun y => 2 * divergence v y ^ 2) S := hG1.const_mul 2
    have hGi : IntegrableOn
        (fun y => 2 * divergence v y ^ 2 + 6 * M ^ 2 * ∑ a : Fin 3, v y a ^ 2) S :=
      hG4.add hG3
    refine (integral_mono hint (hGi.integrable_indicator hS') hdivb).trans (le_of_eq ?_)
    rw [integral_indicator hS', integral_add hG4 hG3,
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun a _ => hG2 a]
  have hcurlI : ∀ a b, (∫ y, (fderiv ℝ w y (EuclideanSpace.single b 1) a -
      fderiv ℝ w y (EuclideanSpace.single a 1) b) ^ 2) ≤
      3 * (∫ y in S, (partialDeriv v y b a - partialDeriv v y a b) ^ 2) +
        3 * M ^ 2 * ((∫ y in S, v y a ^ 2) + ∫ y in S, v y b ^ 2) := by
    intro a b
    have hint : Integrable (fun y => (fderiv ℝ w y (EuclideanSpace.single b 1) a -
        fderiv ℝ w y (EuclideanSpace.single a 1) b) ^ 2) := by
      have e : (fun y => (fderiv ℝ w y (EuclideanSpace.single b 1) a -
          fderiv ℝ w y (EuclideanSpace.single a 1) b) ^ 2) = fun y =>
          fderiv ℝ w y (EuclideanSpace.single b 1) a * fderiv ℝ w y (EuclideanSpace.single b 1) a +
            fderiv ℝ w y (EuclideanSpace.single a 1) b * fderiv ℝ w y (EuclideanSpace.single a 1) b -
            2 * (fderiv ℝ w y (EuclideanSpace.single b 1) a *
              fderiv ℝ w y (EuclideanSpace.single a 1) b) := by
        funext y
        ring
      rw [e]
      exact ((hintw a b a b).add (hintw b a b a)).sub ((hintw a b b a).const_mul 2)
    have hC : IntegrableOn (fun y => (partialDeriv v y b a - partialDeriv v y a b) ^ 2) S :=
      hiS (((hcpd a b).sub (hcpd b a)).pow 2)
    have hA : IntegrableOn (fun y => v y a ^ 2) S := hiS ((hcv a).pow 2)
    have hB : IntegrableOn (fun y => v y b ^ 2) S := hiS ((hcv b).pow 2)
    have hAB : IntegrableOn (fun y => v y a ^ 2 + v y b ^ 2) S := hA.add hB
    have hC3 : IntegrableOn (fun y => 3 * (partialDeriv v y b a - partialDeriv v y a b) ^ 2) S :=
      hC.const_mul 3
    have hAB3 : IntegrableOn (fun y => 3 * M ^ 2 * (v y a ^ 2 + v y b ^ 2)) S :=
      hAB.const_mul (3 * M ^ 2)
    have hGi : IntegrableOn (fun y => 3 * (partialDeriv v y b a - partialDeriv v y a b) ^ 2 +
        3 * M ^ 2 * (v y a ^ 2 + v y b ^ 2)) S := hC3.add hAB3
    refine (integral_mono hint (hGi.integrable_indicator hS') (fun y => hcurlb y a b)).trans
      (le_of_eq ?_)
    rw [integral_indicator hS', integral_add hC3 hAB3,
      integral_const_mul, integral_const_mul, integral_add hA hB]
  -- step 4: combine with the identity
  have hid := integral_divCurl hwC hwc
  calc ∑ a : Fin 3, ∑ b : Fin 3, (∫ y in T, partialDeriv v y b a ^ 2)
      ≤ ∑ a : Fin 3, ∑ b : Fin 3,
          (∫ y, (fderiv ℝ w y (EuclideanSpace.single b 1) a) ^ 2) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hL a b
    _ = _ := hid
    _ ≤ (2 * (∫ y in S, divergence v y ^ 2) + 6 * M ^ 2 * ∑ a : Fin 3, (∫ y in S, v y a ^ 2)) +
        (1 / 2) * ∑ a : Fin 3, ∑ b : Fin 3,
          (3 * (∫ y in S, (partialDeriv v y b a - partialDeriv v y a b) ^ 2) +
            3 * M ^ 2 * ((∫ y in S, v y a ^ 2) + ∫ y in S, v y b ^ 2)) := by
        exact add_le_add hdivI (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hcurlI a b) (by norm_num))
    _ = _ := by
        simp only [Fin.sum_univ_three]
        ring

end QS.MagneticTime
