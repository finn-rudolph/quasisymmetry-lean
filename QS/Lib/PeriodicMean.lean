module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Ring

/-! Integrals over one period of a real function.

Shift invariance, the mean of a function from its derivative (integration by parts), and the
derivative of the weighted integral `t ↦ ∫₀ᵀ v g(v + t) dv` of a periodic mean-zero `g`. -/

public section

namespace QS

/-- Shift invariance of the integral over one period. -/
theorem integral_period_shift {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) (c : ℝ) :
    ∫ u in (0 : ℝ)..T, f (u + c) = ∫ u in (0 : ℝ)..T, f u := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T c]
  simpa using hf.intervalIntegral_add_eq c 0

/-- The integral over one period of a function with derivative `c g` that closes up. -/
theorem integral_eq_of_hasDerivAt_period {a g : ℝ → ℝ} {c T : ℝ}
    (ha : ∀ t, HasDerivAt a (c * g t) t) (hg : Continuous g) (hT : a T = a 0) :
    ∫ t in (0 : ℝ)..T, a t = T * a 0 - c * ∫ t in (0 : ℝ)..T, t * g t := by
  have hcont : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
    (u := fun t => t) (v := a) (u' := fun _ => 1) (v' := fun t => c * g t)
    (fun t _ => hasDerivAt_id t) (fun t _ => ha t)
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
  simp only [one_mul, zero_mul, sub_zero] at hparts
  have h2 : ∫ t in (0 : ℝ)..T, t * (c * g t) = c * ∫ t in (0 : ℝ)..T, t * g t := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [hT] at hparts
  linarith

/-- The derivative of the weighted integral of a periodic mean-zero continuous function. -/
theorem hasDerivAt_weighted_shift {g : ℝ → ℝ} {T : ℝ} (hg : Continuous g)
    (hper : Function.Periodic g T) (hmean : ∫ u in (0 : ℝ)..T, g u = 0) (t : ℝ) :
    HasDerivAt (fun t => ∫ v in (0 : ℝ)..T, v * g (v + t)) (T * g t) t := by
  let H : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, u * g u
  have hHc : Continuous fun u => u * g u := continuous_id.mul hg
  have hH : ∀ t, HasDerivAt H (t * g t) t := fun t =>
    (hHc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hshift : ∀ t, ∫ u in t..T + t, g u = 0 := by
    intro t; rw [add_comm T t, hper.intervalIntegral_add_eq t 0]; simpa using hmean
  have heq : (fun t => ∫ v in (0 : ℝ)..T, v * g (v + t)) = fun t => H (T + t) - H t := by
    funext t
    have e1 : ∫ v in (0 : ℝ)..T, v * g (v + t) = ∫ v in (0 : ℝ)..T, ((v + t) - t) * g (v + t) := by
      congr 1; funext v; ring
    rw [e1, intervalIntegral.integral_comp_add_right (fun u => (u - t) * g u), zero_add]
    have e2 : ∫ u in t..T + t, (u - t) * g u =
        (∫ u in t..T + t, u * g u) - t * ∫ u in t..T + t, g u := by
      calc ∫ u in t..T + t, (u - t) * g u = ∫ u in t..T + t, (u * g u - t * g u) := by
            congr 1; funext u; ring
        _ = (∫ u in t..T + t, u * g u) - ∫ u in t..T + t, t * g u :=
            intervalIntegral.integral_sub (hHc.intervalIntegrable _ _)
              ((continuous_const.mul hg).intervalIntegrable _ _)
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    rw [e2, hshift t, mul_zero, sub_zero]
    simp only [H]
    rw [intervalIntegral.integral_interval_sub_left (hHc.intervalIntegrable _ _)
      (hHc.intervalIntegrable _ _)]
  rw [heq]
  have h1 : HasDerivAt (fun t => H (T + t)) ((T + t) * g (T + t)) t := by
    exact HasDerivAt.comp_const_add T t (hH (T + t))
  have h2 := h1.sub (hH t)
  convert h2 using 1
  rw [add_comm T t, hper t]; ring

end QS
