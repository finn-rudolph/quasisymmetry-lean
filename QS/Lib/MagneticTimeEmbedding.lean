module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Algebra.QuadraticDiscriminant

/-! The Sobolev embedding `H²(B) ⊂ C⁰(B̄)` on a closed ball `B` in `ℝ³`, with an explicit
constant:

`|B| |f y| ≤ √|B| (‖f‖ + 2r Σ_c ‖∂_c f‖ + 8r² Σ_{c,d} ‖∂_d ∂_c f‖)` (norms in `L²(B)`), `y ∈ B`.

To prove the bound, average the second-order Taylor formula
`f y = f z + Df(z)(y − z) + ∫₀¹ (1 − t) D²f(z + t(y − z))[y − z, y − z] dt` over `z ∈ B`. For
fixed `t` the substitution `w = (1 − t) z + t y` has Jacobian `(1 − t)³` and maps `B` into `B`
(convexity). By Cauchy–Schwarz the inner integral is at most `√|B| (1 − t)^{-3/2} ‖∂∂f‖`, and
`∫₀¹ (1 − t)(1 − t)^{-3/2} dt = 2`. -/

public section

namespace QS.MagneticTime

open MeasureTheory Metric Set
open scoped ContDiff

variable {U : Set E3}

/-! ### Calculus along segments -/

private theorem diffAt' (hU : IsOpen U) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {y : E3}
    (hy : y ∈ U) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)

private theorem cdo_apply (hU : IsOpen U) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (e : E3) :
    ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y e) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- Second-order Taylor formula with integral remainder along a segment in a convex `S ⊆ U`. -/
theorem taylor2_segment (hU : IsOpen U) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {S : Set E3}
    (hS : Convex ℝ S) (hSU : S ⊆ U) {y z : E3} (hy : y ∈ S) (hz : z ∈ S) :
    f y - f z - fderiv ℝ f z (y - z) =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * fderiv ℝ (fun w => fderiv ℝ f w (y - z)) (z + t • (y - z)) (y - z) := by
  set e := y - z with he
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, z + t • e ∈ U := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    exact hSU (hS.add_smul_sub_mem hz hy ht)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add z
  have hf1 := cdo_apply hU hf e
  have hf2 := cdo_apply hU hf1 e
  have hg : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => f (z + s • e)) (fderiv ℝ f (z + t • e) e) t := fun t ht =>
    (diffAt' hU hf (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hg1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => fderiv ℝ f (z + s • e) e)
      (fderiv ℝ (fun w => fderiv ℝ f w e) (z + t • e) e) t := fun t ht => by
    have h := (diffAt' hU hf1 (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hline t)
    exact h
  have hcl : Continuous fun s : ℝ => z + s • e := by fun_prop
  have hc1 : ContinuousOn (fun t : ℝ => fderiv ℝ f (z + t • e) e) (uIcc (0 : ℝ) 1) :=
    hf1.continuousOn.comp hcl.continuousOn fun t ht => hmem t ht
  have hc2 : ContinuousOn (fun t : ℝ => fderiv ℝ (fun w => fderiv ℝ f w e) (z + t • e) e)
      (uIcc (0 : ℝ) 1) :=
    hf2.continuousOn.comp hcl.continuousOn fun t ht => hmem t ht
  have hu : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => 1 - s) (-1) t := fun t _ => by
    simpa using (hasDerivAt_id t).const_sub 1
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hg1
    intervalIntegrable_const hc2.intervalIntegrable
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hc1.intervalIntegrable
  have hneg : ∫ t in (0 : ℝ)..1, -1 * fderiv ℝ f (z + t • e) e =
      -∫ t in (0 : ℝ)..1, fderiv ℝ f (z + t • e) e := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext t
    ring
  rw [hneg, ftc] at ibp
  simp only [one_smul, zero_smul, add_zero, sub_self, zero_mul, sub_zero, one_mul] at ibp
  rw [ibp, he, add_sub_cancel]
  ring

/-- `Σ_{c,d} |∂_d ∂_c f|`. -/
@[expose] noncomputable def hessAbs (f : E3 → ℝ) (w : E3) : ℝ :=
  ∑ c : Fin 3, ∑ d : Fin 3,
    |fderiv ℝ (fun v => fderiv ℝ f v (EuclideanSpace.single c 1)) w (EuclideanSpace.single d 1)|

/-- `|Df(z) e| ≤ ‖e‖ Σ_c |∂_c f(z)|`. -/
theorem d1_le (f : E3 → ℝ) (z e : E3) :
    |fderiv ℝ f z e| ≤ ‖e‖ * ∑ c : Fin 3, |fderiv ℝ f z (EuclideanSpace.single c 1)| := by
  have hexp : e = ∑ c : Fin 3, e c • EuclideanSpace.single c (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  have hval : fderiv ℝ f z e = ∑ c : Fin 3, e c * fderiv ℝ f z (EuclideanSpace.single c 1) := by
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hval, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [abs_mul]
  have h := PiLp.norm_apply_le e c
  rw [Real.norm_eq_abs] at h
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- `D²f(w)[e, e] ≤ ‖e‖² Σ_{c,d} |∂_d ∂_c f(w)|`. -/
theorem d2_le (hU : IsOpen U) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {w : E3} (hw : w ∈ U)
    (e : E3) : |fderiv ℝ (fun v => fderiv ℝ f v e) w e| ≤ ‖e‖ ^ 2 * hessAbs f w := by
  unfold hessAbs
  have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) w :=
    (((hf.contDiffAt (hU.mem_nhds hw)).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hD : ∀ e' v : E3, fderiv ℝ (fun v => fderiv ℝ f v e') w v =
      fderiv ℝ (fderiv ℝ f) w v e' := fun e' v => by
    rw [(h1.clm_apply (hasFDerivAt_const e' w)).fderiv]
    simp
  set D := fderiv ℝ (fderiv ℝ f) w
  simp only [hD]
  have hexp : e = ∑ c : Fin 3, e c • EuclideanSpace.single c (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  have hval : D e e = ∑ c : Fin 3, ∑ d : Fin 3,
      e c * (e d * D (EuclideanSpace.single d 1) (EuclideanSpace.single c 1)) := by
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three]
    ring
  have hcoord : ∀ c : Fin 3, |e c| ≤ ‖e‖ := fun c => by
    have h := PiLp.norm_apply_le e c
    rwa [Real.norm_eq_abs] at h
  rw [hval, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul, abs_mul, ← mul_assoc, sq]
  have hc := hcoord c
  have hd := hcoord d
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hc hd (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

/-! ### Cauchy–Schwarz and the change of variables -/

/-- `∫_S φ ≤ √|S| ‖φ‖_{L²(S)}`. -/
theorem setIntegral_le_sqrt {S : Set E3} {φ : E3 → ℝ} (hS : volume S ≠ ⊤)
    (hφ : IntegrableOn φ S) (hφ2 : IntegrableOn (fun y => φ y ^ 2) S) :
    ∫ y in S, φ y ≤ Real.sqrt (volume.real S) * Real.sqrt (∫ y in S, φ y ^ 2) := by
  set A := ∫ y in S, φ y ^ 2 with hAdef
  set P := ∫ y in S, φ y with hPdef
  set V := volume.real S with hVdef
  have hA : 0 ≤ A := integral_nonneg fun y => sq_nonneg _
  have hV : 0 ≤ V := measureReal_nonneg
  have hc : IntegrableOn (fun _ : E3 => (1 : ℝ)) S :=
    integrableOn_const (C := (1 : ℝ)) hS
  have hquad : ∀ t : ℝ, ∫ y in S, (φ y + t) ^ 2 = A + 2 * t * P + t ^ 2 * V := by
    intro t
    have e : (fun y => (φ y + t) ^ 2) = fun y => φ y ^ 2 + (2 * t) * φ y + t ^ 2 * 1 := by
      funext y
      ring
    have i1 : IntegrableOn (fun y => (2 * t) * φ y) S := hφ.const_mul _
    have i2 : IntegrableOn (fun _ : E3 => t ^ 2 * (1 : ℝ)) S := hc.const_mul _
    have i3 : IntegrableOn (fun y => φ y ^ 2 + (2 * t) * φ y) S := hφ2.add i1
    rw [e, integral_add i3 i2, integral_add hφ2 i1, integral_const_mul, setIntegral_const]
    simp only [smul_eq_mul, mul_one]
    rw [← hAdef, ← hPdef, ← hVdef]
    ring
  have hCS : P ^ 2 ≤ A * V := by
    have h := discrim_le_zero (a := V) (b := 2 * P) (c := A) fun t => by
      have h0 : 0 ≤ ∫ y in S, (φ y + t) ^ 2 := integral_nonneg fun y => sq_nonneg _
      rw [hquad t] at h0
      nlinarith [h0]
    rw [discrim] at h
    nlinarith
  have h : |P| ≤ Real.sqrt V * Real.sqrt A := by
    rw [← Real.sqrt_mul hV, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  exact (le_abs_self P).trans h

/-- `∫ h(s z + c) dz = s⁻³ ∫ h` for `s > 0`. -/
theorem integral_comp_affine (h : E3 → ℝ) {s : ℝ} (hs : 0 < s) (c : E3) :
    ∫ z, h (s • z + c) = (s ^ 3)⁻¹ * ∫ w, h w := by
  have h1 := Measure.integral_comp_smul volume (fun u => h (u + c)) s
  rw [finrank_euclideanSpace_fin] at h1
  rw [h1, integral_add_right_eq_self (fun w => h w) c, abs_of_pos (by positivity), smul_eq_mul]

/-- The inner integral: `∫_B φ((1 − t) z + t y) dz ≤ √|B| √((1 − t)⁻³ ∫_B φ²)`. -/
theorem inner_bound {φ : E3 → ℝ} {x₀ y : E3} {r : ℝ}
    (hφc : ContinuousOn φ (closedBall x₀ r)) (hy : y ∈ closedBall x₀ r) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    ∫ z in closedBall x₀ r, φ ((1 - t) • z + t • y) ≤
      Real.sqrt (volume.real (closedBall x₀ r)) *
        Real.sqrt (((1 - t) ^ 3)⁻¹ * ∫ w in closedBall x₀ r, φ w ^ 2) := by
  have hmaps : ∀ z ∈ closedBall x₀ r, (1 - t) • z + t • y ∈ closedBall x₀ r := fun z hz =>
    convex_closedBall x₀ r hz hy (by linarith) ht0 (by ring)
  have hcont : ContinuousOn (fun z => φ ((1 - t) • z + t • y)) (closedBall x₀ r) :=
    hφc.comp (by fun_prop) hmaps
  have hBf : volume (closedBall x₀ r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hi1 : IntegrableOn (fun z => φ ((1 - t) • z + t • y)) (closedBall x₀ r) :=
    hcont.integrableOn_compact (isCompact_closedBall x₀ r)
  have hi2 : IntegrableOn (fun z => φ ((1 - t) • z + t • y) ^ 2) (closedBall x₀ r) :=
    (hcont.pow 2).integrableOn_compact (isCompact_closedBall x₀ r)
  refine (setIntegral_le_sqrt hBf hi1 hi2).trans (mul_le_mul_of_nonneg_left ?_
    (Real.sqrt_nonneg _))
  refine Real.sqrt_le_sqrt ?_
  have hs : 0 < 1 - t := by linarith
  have hφ2 : IntegrableOn (fun w => φ w ^ 2) (closedBall x₀ r) :=
    (hφc.pow 2).integrableOn_compact (isCompact_closedBall x₀ r)
  have hI : Integrable ((closedBall x₀ r).indicator fun w => φ w ^ 2) :=
    hφ2.integrable_indicator measurableSet_closedBall
  have hI' : Integrable
      (fun z => ((closedBall x₀ r).indicator fun w => φ w ^ 2) ((1 - t) • z + t • y)) :=
    (hI.comp_add_right (t • y)).comp_smul hs.ne'
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
    ← integral_comp_affine _ hs]
  refine integral_mono (hi2.integrable_indicator measurableSet_closedBall) hI' fun z => ?_
  by_cases hz : z ∈ closedBall x₀ r
  · rw [indicator_of_mem hz, indicator_of_mem (hmaps z hz)]
  · rw [indicator_of_notMem hz]
    exact indicator_nonneg (fun w _ => sq_nonneg (φ w)) _

/-! ### The averaged remainder -/

/-- `∫₀¹ (1 − t)^{-1/2} dt = 2`. -/
private theorem integral_one_sub_rpow :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ (-(1 / 2 : ℝ)) = 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) 1]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), Real.one_rpow]
  norm_num

private theorem intervalIntegrable_one_sub_rpow :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (a := 1) (b := 0)
    (by norm_num)).comp_sub_left 1
  simpa only [sub_self, sub_zero] using h

/-- `s · √(s⁻³ X) = √X · s^{-1/2}` for `s > 0`. -/
private theorem mul_sqrt_inv_cube {s X : ℝ} (hs : 0 < s) :
    s * Real.sqrt ((s ^ 3)⁻¹ * X) = Real.sqrt X * s ^ (-(1 / 2 : ℝ)) := by
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hs3 : Real.sqrt (s ^ 3) = s * Real.sqrt s := by
    rw [show s ^ 3 = s ^ 2 * s by ring, Real.sqrt_mul (sq_nonneg s) s, Real.sqrt_sq hs.le]
  rw [Real.sqrt_mul (inv_nonneg.2 (pow_nonneg hs.le 3)), Real.sqrt_inv, hs3,
    Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  field_simp

/-- The averaged Taylor remainder:
`∫_B ∫₀¹ (1 − t) φ(z + t(y − z)) dt dz ≤ 2 √|B| ‖φ‖_{L²(B)}` for `φ ≥ 0`, `y ∈ B`. -/
theorem avg_bound {φ : E3 → ℝ} (hφm : Measurable φ) (hφ0 : ∀ w, 0 ≤ φ w) {x₀ y : E3} {r : ℝ}
    (hφc : ContinuousOn φ (closedBall x₀ r)) (hy : y ∈ closedBall x₀ r) :
    Integrable (fun z => ∫ t in (0 : ℝ)..1, (1 - t) * φ (z + t • (y - z)))
        (volume.restrict (closedBall x₀ r)) ∧
      ∫ z in closedBall x₀ r, (∫ t in (0 : ℝ)..1, (1 - t) * φ (z + t • (y - z))) ≤
        2 * (Real.sqrt (volume.real (closedBall x₀ r)) *
          Real.sqrt (∫ w in closedBall x₀ r, φ w ^ 2)) := by
  set F : E3 × ℝ → ℝ := fun p => (1 - p.2) * φ (p.1 + p.2 • (y - p.1)) with hFdef
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hφc
  have : IsFiniteMeasure (volume.restrict (closedBall x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have hFm : Measurable F := by
    have h1 : Measurable fun p : E3 × ℝ => p.1 + p.2 • (y - p.1) := by fun_prop
    exact (measurable_const.sub measurable_snd).mul (hφm.comp h1)
  have hFi : Integrable F
      ((volume.restrict (closedBall x₀ r)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable M ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_closedBall.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := hp
    have hw : p.1 + p.2 • (y - p.1) ∈ closedBall x₀ r :=
      (convex_closedBall x₀ r).add_smul_sub_mem hp1 hy ⟨hp2.1.le, hp2.2⟩
    have h1 : |1 - p.2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hp2.1, hp2.2]
    have h2 : |φ (p.1 + p.2 • (y - p.1))| ≤ M := by
      have := hM _ hw
      rwa [Real.norm_eq_abs] at this
    calc ‖F p‖ = |1 - p.2| * |φ (p.1 + p.2 • (y - p.1))| := by
          rw [Real.norm_eq_abs, hFdef, abs_mul]
      _ ≤ 1 * M := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hEq : (fun z => ∫ t in (0 : ℝ)..1, (1 - t) * φ (z + t • (y - z))) =
      fun z => ∫ t, F (z, t) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    funext z
    rw [intervalIntegral.integral_of_le zero_le_one]
  refine ⟨by rw [hEq]; exact hFi.integral_prod_left, ?_⟩
  rw [hEq, integral_integral_swap (f := fun z t => F (z, t)) hFi]
  set X := ∫ w in closedBall x₀ r, φ w ^ 2
  set V := volume.real (closedBall x₀ r)
  have hb : IntegrableOn (fun t : ℝ => (Real.sqrt V * Real.sqrt X) * (1 - t) ^ (-(1 / 2 : ℝ)))
      (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_one_sub_rpow.const_mul _)
  have hG0 : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ ∫ z in closedBall x₀ r, F (z, t) := fun t ht =>
    integral_nonneg fun z => mul_nonneg (by linarith [ht.2]) (hφ0 _)
  have hGb : ∀ t ∈ Ioc (0 : ℝ) 1, ∫ z in closedBall x₀ r, F (z, t) ≤
      (Real.sqrt V * Real.sqrt X) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1
      have h0 : ∫ z in closedBall x₀ r, F (z, 1) = 0 := by
        simp [hFdef]
      rw [h0]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by norm_num) _)
    · have hs : 0 < 1 - t := by linarith
      have hrw : ∀ z : E3, F (z, t) = (1 - t) * φ ((1 - t) • z + t • y) := fun z => by
        simp only [hFdef]
        congr 2
        rw [smul_sub, sub_smul, one_smul]
        abel
      simp only [hrw]
      rw [integral_const_mul]
      calc (1 - t) * ∫ z in closedBall x₀ r, φ ((1 - t) • z + t • y)
          ≤ (1 - t) * (Real.sqrt V * Real.sqrt (((1 - t) ^ 3)⁻¹ * X)) :=
            mul_le_mul_of_nonneg_left (inner_bound hφc hy ht.1.le h1) hs.le
        _ = Real.sqrt V * ((1 - t) * Real.sqrt (((1 - t) ^ 3)⁻¹ * X)) := by ring
        _ = (Real.sqrt V * Real.sqrt X) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
            rw [mul_sqrt_inv_cube hs]
            ring
  calc ∫ t, (∫ z, F (z, t) ∂(volume.restrict (closedBall x₀ r))) ∂(volume.restrict (Ioc 0 1))
      ≤ ∫ t in Ioc (0 : ℝ) 1, (Real.sqrt V * Real.sqrt X) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
        refine integral_mono_of_nonneg ?_ hb ?_
        · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hG0)
        · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hGb)
    _ = 2 * (Real.sqrt V * Real.sqrt X) := by
        rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
          integral_one_sub_rpow]
        ring

/-! ### Minkowski and the assembly -/

private theorem l2_add_le {S : Set E3} {f g : E3 → ℝ} (hf : IntegrableOn (fun y => f y ^ 2) S)
    (hg : IntegrableOn (fun y => g y ^ 2) S) (hfg : IntegrableOn (fun y => f y * g y) S) :
    Real.sqrt (∫ y in S, (f y + g y) ^ 2) ≤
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
  have hsum : ∫ y in S, (f y + g y) ^ 2 = A + 2 * P + B := by
    have h := hquad 1
    simp only [one_mul, mul_one, one_pow] at h
    exact h
  rw [hsum]
  calc Real.sqrt (A + 2 * P + B) ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB])
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (by positivity)

/-- Minkowski's inequality in `L²(S)` for finite sums of continuous functions on a compact `S`. -/
theorem l2_sum_le {ι : Type*} (s : Finset ι) {S : Set E3} (hS : IsCompact S) {g : ι → E3 → ℝ}
    (hg : ∀ i, ContinuousOn (g i) S) :
    Real.sqrt (∫ y in S, (∑ i ∈ s, g i y) ^ 2) ≤ ∑ i ∈ s, Real.sqrt (∫ y in S, g i y ^ 2) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    have hc : ContinuousOn (fun y => ∑ j ∈ s, g j y) S :=
      continuousOn_finsetSum s fun j _ => hg j
    refine (l2_add_le (((hg i).pow 2).integrableOn_compact hS) ((hc.pow 2).integrableOn_compact hS)
      (((hg i).mul hc).integrableOn_compact hS)).trans ?_
    exact add_le_add le_rfl ih

/-- **Sobolev embedding** `H²(B) ⊂ C⁰(B̄)` on a closed ball `B = B(x₀, r) ⊆ U`, with explicit constant:
`|B| |f y| ≤ √|B| (‖f‖ + 2r Σ_c ‖∂_c f‖ + 8r² Σ_{c,d} ‖∂_d ∂_c f‖)`, norms in `L²(B)`. -/
theorem ball_sup_le (hU : IsOpen U) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x₀ : E3} {r : ℝ}
    (hB : closedBall x₀ r ⊆ U) {y : E3} (hy : y ∈ closedBall x₀ r) :
    volume.real (closedBall x₀ r) * |f y| ≤ Real.sqrt (volume.real (closedBall x₀ r)) *
      (Real.sqrt (∫ z in closedBall x₀ r, f z ^ 2) +
        2 * r * ∑ c : Fin 3, Real.sqrt (∫ z in closedBall x₀ r,
          fderiv ℝ f z (EuclideanSpace.single c 1) ^ 2) +
        8 * r ^ 2 * ∑ c : Fin 3, ∑ d : Fin 3, Real.sqrt (∫ z in closedBall x₀ r,
          fderiv ℝ (fun v => fderiv ℝ f v (EuclideanSpace.single c 1)) z
            (EuclideanSpace.single d 1) ^ 2)) := by
  have hr : 0 ≤ r := dist_nonneg.trans hy
  have hK := isCompact_closedBall x₀ r
  have hBf : volume (closedBall x₀ r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hd1 : ∀ c : Fin 3, ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (EuclideanSpace.single c 1)) U :=
    fun c => cdo_apply hU hf _
  have hX : ∀ c d : Fin 3, ContDiffOn ℝ ∞ (fun z => fderiv ℝ
      (fun v => fderiv ℝ f v (EuclideanSpace.single c 1)) z (EuclideanSpace.single d 1)) U :=
    fun c d => cdo_apply hU (hd1 c) _
  have hGc : ContinuousOn (hessAbs f) U := by
    unfold hessAbs
    exact continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ =>
      (hX c d).continuousOn.abs
  have hGm : Measurable (hessAbs f) := by
    unfold hessAbs
    exact Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun d _ =>
      continuous_abs.measurable.comp (measurable_fderiv_apply_const ℝ _ _)
  have hG0 : ∀ w, 0 ≤ hessAbs f w := fun w =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => abs_nonneg _
  obtain ⟨hΦi, hΦb⟩ := avg_bound hGm hG0 (hGc.mono hB) hy
  -- the pointwise inequality
  have hP : ∀ z ∈ closedBall x₀ r, |f y| ≤ |f z| +
      2 * r * ∑ c : Fin 3, |fderiv ℝ f z (EuclideanSpace.single c 1)| +
      4 * r ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * hessAbs f (z + t • (y - z)) := by
    intro z hz
    have hT := taylor2_segment hU hf (convex_closedBall x₀ r) hB hy hz
    set e := y - z with he
    have hen : ‖e‖ ≤ 2 * r := by
      have h1 : dist y x₀ ≤ r := hy
      have h2 : dist z x₀ ≤ r := hz
      calc ‖e‖ = dist y z := (dist_eq_norm y z).symm
        _ ≤ dist y x₀ + dist z x₀ := dist_triangle_right y z x₀
        _ ≤ 2 * r := by linarith
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, z + t • e ∈ U := fun t ht =>
      hB ((convex_closedBall x₀ r).add_smul_sub_mem hz hy ht)
    have hmem' : ∀ t ∈ uIcc (0 : ℝ) 1, z + t • e ∈ U := fun t ht =>
      hmem t (by rwa [uIcc_of_le zero_le_one] at ht)
    have hcl : Continuous fun t : ℝ => z + t • e := by fun_prop
    have hc2 : ContinuousOn
        (fun t : ℝ => (1 - t) * fderiv ℝ (fun w => fderiv ℝ f w e) (z + t • e) e) (uIcc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul
        ((cdo_apply hU (cdo_apply hU hf e) e).continuousOn.comp hcl.continuousOn hmem')
    have hcG : ContinuousOn (fun t : ℝ => (1 - t) * hessAbs f (z + t • e)) (uIcc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul (hGc.comp hcl.continuousOn hmem')
    have hΦ0 : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) * hessAbs f (z + t • e) :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht =>
        mul_nonneg (by linarith [ht.2]) (hG0 _)
    have hRem : |∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fun w => fderiv ℝ f w e) (z + t • e) e| ≤
        ‖e‖ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * hessAbs f (z + t • e) := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      refine intervalIntegral.integral_mono_on zero_le_one hc2.abs.intervalIntegrable
        (hcG.intervalIntegrable.const_mul _) fun t ht => ?_
      have h1 : 0 ≤ 1 - t := by linarith [ht.2]
      rw [abs_mul, abs_of_nonneg h1]
      calc (1 - t) * |fderiv ℝ (fun w => fderiv ℝ f w e) (z + t • e) e|
          ≤ (1 - t) * (‖e‖ ^ 2 * hessAbs f (z + t • e)) :=
            mul_le_mul_of_nonneg_left (d2_le hU hf (hmem t ht) e) h1
        _ = ‖e‖ ^ 2 * ((1 - t) * hessAbs f (z + t • e)) := by ring
    have hD1 := d1_le f z e
    have hS1 : 0 ≤ ∑ c : Fin 3, |fderiv ℝ f z (EuclideanSpace.single c 1)| :=
      Finset.sum_nonneg fun c _ => abs_nonneg _
    have hfy : f y = f z + fderiv ℝ f z e +
        ∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fun w => fderiv ℝ f w e) (z + t • e) e := by
      linarith [hT]
    have he2 : ‖e‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hen 2
    rw [hfy]
    refine (abs_add_three _ _ _).trans ?_
    have a1 : |fderiv ℝ f z e| ≤ 2 * r * ∑ c : Fin 3, |fderiv ℝ f z (EuclideanSpace.single c 1)| :=
      hD1.trans (mul_le_mul_of_nonneg_right hen hS1)
    have a2 : ‖e‖ ^ 2 * (∫ t in (0 : ℝ)..1, (1 - t) * hessAbs f (z + t • e)) ≤
        (2 * r) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * hessAbs f (z + t • e) :=
      mul_le_mul_of_nonneg_right he2 hΦ0
    nlinarith [hRem, a1, a2]
  -- integrate over the ball
  set V := volume.real (closedBall x₀ r) with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  have i1 : IntegrableOn (fun z => |f z|) (closedBall x₀ r) :=
    (hf.continuousOn.mono hB).abs.integrableOn_compact hK
  have i2c : ∀ c : Fin 3, IntegrableOn (fun z => |fderiv ℝ f z (EuclideanSpace.single c 1)|)
      (closedBall x₀ r) := fun c =>
    ((hd1 c).continuousOn.mono hB).abs.integrableOn_compact hK
  have i2 : IntegrableOn (fun z => ∑ c : Fin 3, |fderiv ℝ f z (EuclideanSpace.single c 1)|)
      (closedBall x₀ r) := integrable_finsetSum _ fun c _ => i2c c
  have i3 : IntegrableOn (fun z => ∫ t in (0 : ℝ)..1, (1 - t) * hessAbs f (z + t • (y - z)))
      (closedBall x₀ r) := hΦi
  have j3 : IntegrableOn
      (fun z => 2 * r * ∑ c : Fin 3, |fderiv ℝ f z (EuclideanSpace.single c 1)|)
      (closedBall x₀ r) := i2.const_mul _
  have j1 : IntegrableOn
      (fun z => |f z| + 2 * r * ∑ c : Fin 3, |fderiv ℝ f z (EuclideanSpace.single c 1)|)
      (closedBall x₀ r) := i1.add j3
  have j2 : IntegrableOn
      (fun z => 4 * r ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * hessAbs f (z + t • (y - z)))
      (closedBall x₀ r) := i3.const_mul _
  have j4 : IntegrableOn
      (fun z => |f z| + 2 * r * ∑ c : Fin 3, |fderiv ℝ f z (EuclideanSpace.single c 1)| +
        4 * r ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * hessAbs f (z + t • (y - z)))
      (closedBall x₀ r) := j1.add j2
  have main := setIntegral_mono_on (integrableOn_const hBf (C := |f y|)) j4
    measurableSet_closedBall hP
  rw [setIntegral_const, smul_eq_mul, integral_add j1 j2, integral_add i1 j3, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun c _ => i2c c] at main
  -- the three `L²` bounds
  have b1 : ∫ z in closedBall x₀ r, |f z| ≤
      Real.sqrt V * Real.sqrt (∫ z in closedBall x₀ r, f z ^ 2) := by
    have h := setIntegral_le_sqrt hBf i1
      (((hf.continuousOn.mono hB).abs.pow 2).integrableOn_compact hK)
    simpa only [sq_abs] using h
  have b2 : (∑ c : Fin 3, ∫ z in closedBall x₀ r, |fderiv ℝ f z (EuclideanSpace.single c 1)|) ≤
      Real.sqrt V * ∑ c : Fin 3, Real.sqrt (∫ z in closedBall x₀ r,
        fderiv ℝ f z (EuclideanSpace.single c 1) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h := setIntegral_le_sqrt hBf (i2c c)
      ((((hd1 c).continuousOn.mono hB).abs.pow 2).integrableOn_compact hK)
    simpa only [sq_abs] using h
  have hGl2 : Real.sqrt (∫ w in closedBall x₀ r, hessAbs f w ^ 2) ≤
      ∑ c : Fin 3, ∑ d : Fin 3, Real.sqrt (∫ z in closedBall x₀ r,
        fderiv ℝ (fun v => fderiv ℝ f v (EuclideanSpace.single c 1)) z
          (EuclideanSpace.single d 1) ^ 2) := by
    unfold hessAbs
    refine (l2_sum_le Finset.univ hK fun c => continuousOn_finsetSum _ fun d _ =>
      ((hX c d).continuousOn.mono hB).abs).trans (Finset.sum_le_sum fun c _ => ?_)
    have h := l2_sum_le Finset.univ hK fun d => ((hX c d).continuousOn.mono hB).abs
    simpa only [sq_abs] using h
  have b3 : 4 * r ^ 2 * ∫ z in closedBall x₀ r,
      (∫ t in (0 : ℝ)..1, (1 - t) * hessAbs f (z + t • (y - z))) ≤
      4 * r ^ 2 * (2 * (Real.sqrt V * ∑ c : Fin 3, ∑ d : Fin 3, Real.sqrt (∫ z in closedBall x₀ r,
        fderiv ℝ (fun v => fderiv ℝ f v (EuclideanSpace.single c 1)) z
          (EuclideanSpace.single d 1) ^ 2))) := by
    refine mul_le_mul_of_nonneg_left (hΦb.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGl2 (Real.sqrt_nonneg _))
      (by norm_num)
  have b2' := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ 2 * r)
  nlinarith [main, b1, b2', b3]

end QS.MagneticTime
