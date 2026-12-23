module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted Chebyshev inequality for oppositely ordered functions. -/

public section

namespace QS

open MeasureTheory

/-- **Weighted Chebyshev inequality.** For oppositely ordered functions `f, g` with density `w ≥ 0`,
we have `(∫ w)(∫ w f g) ≤ (∫ w f)(∫ w g)`. It suffices that the weighted product
`w(x) w(y) (f(x) − f(y)) (g(x) − g(y))` be nonpositive almost everywhere for `ν × ν`. -/
theorem integral_weight_mul_le_of_opposite {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite ν] {w f g : β → ℝ} (hw : Integrable w ν) (hwf : Integrable (fun x => w x * f x) ν)
    (hwg : Integrable (fun x => w x * g x) ν)
    (hwfg : Integrable (fun x => w x * (f x * g x)) ν)
    (hopp : ∀ᵐ z ∂(ν.prod ν), w z.1 * w z.2 * ((f z.1 - f z.2) * (g z.1 - g z.2)) ≤ 0) :
    (∫ x, w x ∂ν) * ∫ x, w x * (f x * g x) ∂ν ≤
      (∫ x, w x * f x ∂ν) * ∫ x, w x * g x ∂ν := by
  have key : ∫ z, w z.1 * w z.2 * ((f z.1 - f z.2) * (g z.1 - g z.2)) ∂(ν.prod ν) ≤ 0 :=
    integral_nonpos_of_ae hopp
  have h1 : Integrable (fun z : β × β => w z.1 * (f z.1 * g z.1) * w z.2) (ν.prod ν) :=
    hwfg.mul_prod hw
  have h2 : Integrable (fun z : β × β => w z.1 * f z.1 * (w z.2 * g z.2)) (ν.prod ν) :=
    hwf.mul_prod hwg
  have h3 : Integrable (fun z : β × β => w z.1 * g z.1 * (w z.2 * f z.2)) (ν.prod ν) :=
    hwg.mul_prod hwf
  have h4 : Integrable (fun z : β × β => w z.1 * (w z.2 * (f z.2 * g z.2))) (ν.prod ν) :=
    hw.mul_prod hwfg
  have expand : (fun z : β × β => w z.1 * w z.2 * ((f z.1 - f z.2) * (g z.1 - g z.2))) =
      fun z => w z.1 * (f z.1 * g z.1) * w z.2 - w z.1 * f z.1 * (w z.2 * g z.2) -
        w z.1 * g z.1 * (w z.2 * f z.2) + w z.1 * (w z.2 * (f z.2 * g z.2)) := by
    funext z; ring
  rw [expand, integral_add, integral_sub, integral_sub,
    integral_prod_mul (fun x => w x * (f x * g x)) w,
    integral_prod_mul (fun x => w x * f x) (fun x => w x * g x),
    integral_prod_mul (fun x => w x * g x) (fun x => w x * f x),
    integral_prod_mul w (fun x => w x * (f x * g x))] at key
  rotate_left
  · exact h1
  · exact h2
  · exact h1.sub h2
  · exact h3
  · exact (h1.sub h2).sub h3
  · exact h4
  linarith

/-- The weighted Chebyshev inequality on a compact interval, for continuous data. -/
theorem intervalIntegral_weight_mul_le_of_opposite {a b : ℝ} (hab : a ≤ b) {w f g : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (hw0 : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hopp : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, (f s - f t) * (g s - g t) ≤ 0) :
    (∫ t in a..b, w t) * (∫ t in a..b, w t * (f t * g t)) ≤
      (∫ t in a..b, w t * f t) * (∫ t in a..b, w t * g t) := by
  simp only [intervalIntegral.integral_of_le hab]
  have hI : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc a b) →
      Integrable φ (volume.restrict (Set.Ioc a b)) := fun hφ =>
    (hφ.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine integral_weight_mul_le_of_opposite (hI hw) (hI (hw.mul hf)) (hI (hw.mul hg))
    (hI (hw.mul (hf.mul hg))) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  have hz1 := Set.Ioc_subset_Icc_self hz.1
  have hz2 := Set.Ioc_subset_Icc_self hz.2
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw0 _ hz1) (hw0 _ hz2))
    (hopp _ hz1 _ hz2)

end QS
