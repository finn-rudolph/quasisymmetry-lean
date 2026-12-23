module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp

/-! A `C¹` curve `γ` avoiding the origin has a continuous azimuth lift, a `C¹` angle `φ` with
`γ = |γ| e^{iφ}` and `φ' = Im (γ'/γ)`. Applied to the complex coordinate of a curve in the plane
orthogonal to the axis, `φ` is its azimuth. The proof integrates the logarithmic derivative. -/

public section

namespace QS

open Complex

/-- **Azimuth lift.** A `C¹` curve in `ℂ \ {0}` has a differentiable angle `φ`,
`γ t = |γ t| e^{i φ(t)}`, with `φ' = Im (γ'/γ)`. -/
theorem exists_azimuth_lift {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (h0 : ∀ t, γ t ≠ 0) :
    ∃ φ : ℝ → ℝ, (∀ t, γ t = (‖γ t‖ : ℂ) * exp ((φ t : ℂ) * I)) ∧
      ∀ t, HasDerivAt φ ((deriv γ t / γ t).im) t := by
  have hγd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    ((hγ.differentiable one_ne_zero) t).hasDerivAt
  have hf : Continuous fun s => deriv γ s / γ s :=
    (hγ.continuous_deriv le_rfl).div hγ.continuous h0
  set L : ℝ → ℂ := fun t => log (γ 0) + ∫ s in (0 : ℝ)..t, deriv γ s / γ s with hLdef
  have hL : ∀ t, HasDerivAt L (deriv γ t / γ t) t := fun t =>
    ((hf.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  -- `γ e^{-L}` is constant
  have hh : ∀ t, HasDerivAt (fun t => γ t * exp (-L t)) 0 t := fun t => by
    have h1 := (hγd t).mul (hL t).neg.cexp
    refine h1.congr_deriv ?_
    field_simp [h0 t]
    ring
  have hconst : ∀ t, γ t * exp (-L t) = 1 := fun t => by
    have := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt) (fun t => (hh t).deriv) t 0
    rw [this]
    simp only [hLdef, intervalIntegral.integral_same, add_zero, exp_neg, exp_log (h0 0)]
    exact mul_inv_cancel₀ (h0 0)
  have hexp : ∀ t, γ t = exp (L t) := fun t => by
    have := hconst t
    rw [exp_neg] at this
    have hne : exp (L t) ≠ 0 := exp_ne_zero _
    field_simp at this
    exact this
  refine ⟨fun t => (L t).im, fun t => ?_, fun t => ?_⟩
  · have hn : ‖γ t‖ = Real.exp (L t).re := by rw [hexp t, norm_exp]
    rw [hn, ofReal_exp]
    conv_lhs => rw [hexp t, ← re_add_im (L t)]
    rw [exp_add]
  · exact (imCLM.hasFDerivAt.comp_hasDerivAt t (hL t)).congr_deriv (by simp)

end QS
