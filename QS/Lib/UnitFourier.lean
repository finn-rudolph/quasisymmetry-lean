module

public import QS.Lib.AnalyticFlow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Fourier coefficients of periodic functions with a parameter (step C1.3)

For a function `f` of period one, `coeff f n = ∫₀¹ f(t) e^{-2πint} dt`. A
shift of `f` multiplies the coefficients by a phase. A continuous periodic
function whose coefficients all vanish is zero. If `f` depends analytically
on `(t, x)`, the coefficients are analytic in `x`, and the derivative in
`x` may be taken under the integral.
-/

@[expose] public section

namespace QS.UnitFourier

open Set Filter Topology MeasureTheory Complex
open scoped ComplexConjugate

/-- The frequency `2πin`. -/
noncomputable def freq (n : ℤ) : ℂ := 2 * Real.pi * Complex.I * n

/-- The Fourier coefficient `∫₀¹ f(t) e^{-2πint} dt`. -/
noncomputable def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, exp (-(freq n * t)) * f t

/-- The coefficients of a shifted function: `coeff (f(· + a)) n = e^{2πina} coeff f n`. -/
theorem shift {f : ℝ → ℂ} (hp : Function.Periodic f 1) (n : ℤ) (a : ℝ) :
    coeff (fun t => f (t + a)) n = exp (freq n * a) * coeff f n := by
  let g (t : ℝ) := exp (-(freq n * t)) * f t
  have hg : Function.Periodic g 1 := by
    intro t
    dsimp [g]
    rw [hp t, ofReal_add, ofReal_one]
    rw [show -(freq n * ((t : ℂ) + 1)) =
      -(freq n * t) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by unfold freq; push_cast; ring]
    rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hi : (∫ t in (0 : ℝ)..1, g (t + a)) = ∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm _ a, hg.intervalIntegral_add_eq a 0,
      zero_add]
  have he : (fun t : ℝ => exp (-(freq n * t)) * f (t + a)) =
      fun t : ℝ => exp (freq n * a) * g (t + a) := by
    funext t
    dsimp [g]
    rw [← mul_assoc, ← exp_add, ofReal_add]
    congr 2
    ring
  unfold coeff
  rw [he, intervalIntegral.integral_const_mul, hi]

/-- For a real function, the coefficient at `-n` is the conjugate of the one at `n`. -/
theorem neg {f : ℝ → ℂ} (hr : ∀ t, conj (f t) = f t) (n : ℤ) :
    coeff f (-n) = conj (coeff f n) := by
  unfold coeff
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  simp only [map_mul, hr, ← exp_conj, map_neg, freq, conj_I, map_intCast, conj_ofReal,
    map_ofNat, Int.cast_neg, mul_neg, neg_mul]

/-- A continuous function of period one whose Fourier coefficients all vanish is zero. -/
theorem zero {f : ℝ → ℂ} (hp : Function.Periodic f 1) (hc : Continuous f)
    (hz : ∀ n : ℤ, coeff f n = 0) (t : ℝ) : f t = 0 := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨hp.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr hc⟩
  have h (n : ℤ) : fourierCoeff F n = 0 := by
    rw [← hz n, fourierCoeff_eq_intervalIntegral F n 0, div_one, one_smul, zero_add]
    unfold coeff
    simp only [fourier_coe_apply, smul_eq_mul, ofReal_one, div_one, Int.cast_neg, mul_neg,
      neg_mul, freq]
    rfl
  have hs : Summable (fourierCoeff F) := by simp [funext h]
  have he := has_pointwise_sum_fourier_series_of_summable hs (t : AddCircle (1 : ℝ))
  simp only [h, zero_smul] at he
  exact he.unique hasSum_zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {f : ℝ × E → ℂ}

/-- The coefficients of a jointly analytic family are analytic in the parameter. -/
theorem analytic (ho : IsOpen U) (hf : AnalyticOnNhd ℝ f (univ ×ˢ U)) (n : ℤ) :
    AnalyticOnNhd ℝ (fun x => coeff (fun t => f (t,x)) n) U := by
  let H (z : ℝ × E) := exp (-(freq n * z.1)) * f z
  have hH : AnalyticOnNhd ℝ H (univ ×ˢ U) := by
    intro z hz
    exact (analyticAt_cexp.restrictScalars.comp
      (analyticAt_const.mul ((ofRealCLM.analyticAt _).comp analyticAt_fst)).neg).mul (hf z hz)
  intro x hx
  exact (SmoothFlow.analyticOnNhd_intervalIntegral ho hH 0 (1,x) ⟨trivial,hx⟩).comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl

omit [FiniteDimensional ℝ E] in
/-- The derivative in the parameter is jointly continuous. -/
theorem space (hf : AnalyticOnNhd ℝ f (univ ×ˢ U)) :
    ContinuousOn (fun z : E × ℝ => fderiv ℝ (fun y => f (z.2,y)) z.1) (U ×ˢ univ) := by
  have he (z : E × ℝ) (hz : z ∈ U ×ˢ (univ : Set ℝ)) :
      fderiv ℝ (fun y => f (z.2,y)) z.1 =
      (fderiv ℝ f (z.2,z.1)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    exact ((hf _ ⟨trivial,hz.1⟩).differentiableAt.hasFDerivAt.comp z.1
      ((hasFDerivAt_const (𝕜 := ℝ) z.2 z.1).prodMk (hasFDerivAt_id _))).fderiv
  apply ContinuousOn.congr _ he
  exact (hf.fderiv.continuousOn.comp (s := U ×ˢ univ) continuous_swap.continuousOn
    (fun z hz => ⟨trivial,hz.1⟩)).clm_comp continuousOn_const

omit [FiniteDimensional ℝ E] in
/-- The derivative of a coefficient in the parameter is the coefficient of
the derivative. -/
theorem deriv (ho : IsOpen U) (hf : AnalyticOnNhd ℝ f (univ ×ˢ U)) {x : E} (hx : x ∈ U)
    (n : ℤ) (v : E) :
    fderiv ℝ (fun y => coeff (fun t => f (t,y)) n) x v =
      coeff (fun t => fderiv ℝ (fun y => f (t,y)) x v) n := by
  let H (z : ℝ × E) := exp (-(freq n * z.1)) * f z
  have hH : AnalyticOnNhd ℝ H (univ ×ˢ U) := by
    intro z hz
    exact (analyticAt_cexp.restrictScalars.comp
      (analyticAt_const.mul ((ofRealCLM.analyticAt _).comp analyticAt_fst)).neg).mul (hf z hz)
  have hc : Continuous (fun t => fderiv ℝ (fun y => H (t,y)) x) :=
    continuousOn_univ.mp ((space hH).comp (f := fun t => (x,t)) (by fun_prop)
      fun t _ => ⟨hx,trivial⟩)
  have hd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (𝕜 := ℝ) (f := fun y t => H (t,y)) (a := 0) (b := 1) (ho.mem_nhds hx)
    (hH.continuousOn.comp continuous_swap.continuousOn (fun z hz => ⟨trivial,hz.1⟩))
    (fun t _ y hy => ((hH (t,y) ⟨trivial,hy⟩).comp_of_eq (analyticAt_const.prod analyticAt_id)
      rfl).differentiableAt.differentiableWithinAt)
    ((space hH).mono (prod_mono Subset.rfl (subset_univ _)))
  change fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, H (t,y)) x v = _
  rw [hd.fderiv, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  have ht : DifferentiableAt ℝ (fun y => f (t,y)) x :=
    ((hf (t,x) ⟨trivial,hx⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  exact DFunLike.congr_fun (ht.hasFDerivAt.const_mul (exp (-(freq n * t)))).fderiv v

end QS.UnitFourier
