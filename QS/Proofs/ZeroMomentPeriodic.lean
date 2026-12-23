module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Periodic calculus on the line for `ZeroHessianMoments`. General facts, not about MHD.

* `exists_periodic_primitive`: a smooth periodic function with zero integral over a period has a
  smooth periodic primitive with any initial value (the shear `m` of `ZeroHessianMoments`).
* `eq_mean_of_hasDerivAt`: if a periodic `f` has derivative `D - c` with continuous `D`, then `c`
  is the mean of `D` (the two subtractions of `ZeroHessianMoments`). -/

public section

namespace QS.ZeroMoment

open scoped ContDiff

/-- A smooth periodic function with zero integral over one period has a smooth periodic primitive
with any initial value. -/
theorem exists_periodic_primitive {g : ℝ → ℝ} {P : ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : Function.Periodic g P) (hmean : ∫ l in (0 : ℝ)..P, g l = 0) (h : ℝ) :
    ∃ m : ℝ → ℝ, m 0 = h ∧ Function.Periodic m P ∧ ContDiff ℝ ∞ m ∧
      ∀ l, HasDerivAt m (g l) l := by
  have hc : Continuous g := hg.continuous
  have hd : ∀ l, HasDerivAt (fun l => h + ∫ t in (0 : ℝ)..l, g t) (g l) l := fun l =>
    ((hc.integral_hasStrictDerivAt 0 l).hasDerivAt).const_add h
  refine ⟨fun l => h + ∫ t in (0 : ℝ)..l, g t, by simp, ?_, ?_, hd⟩
  · intro l
    have hi : IntervalIntegrable g MeasureTheory.volume 0 l := hc.intervalIntegrable _ _
    have hi' : IntervalIntegrable g MeasureTheory.volume l (l + P) := hc.intervalIntegrable _ _
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hi',
      hper.intervalIntegral_add_eq l 0, zero_add, hmean, add_zero]
  · have hderiv : deriv (fun l => h + ∫ t in (0 : ℝ)..l, g t) = g :=
      funext fun l => (hd l).deriv
    refine contDiff_infty_iff_deriv.2 ⟨fun l => (hd l).differentiableAt, ?_⟩
    rw [hderiv]
    exact hg

/-- If a function closing up over `[0, P]` has derivative `D - c` with continuous `D`, then `c`
is the mean of `D`. -/
theorem eq_mean_of_hasDerivAt {f D : ℝ → ℝ} {P c : ℝ} (hP : 0 < P)
    (hf : ∀ l, HasDerivAt f (D l - c) l) (hD : Continuous D) (hper : f P = f 0) :
    c = (∫ l in (0 : ℝ)..P, D l) / P := by
  have hint : ∫ l in (0 : ℝ)..P, (D l - c) = f P - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun l _ => hf l)
      ((hD.sub continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hD.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, hper, sub_self] at hint
  simp only [sub_zero, smul_eq_mul] at hint
  field_simp
  linarith

end QS.ZeroMoment
