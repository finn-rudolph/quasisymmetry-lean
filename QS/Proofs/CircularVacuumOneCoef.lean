module

public import QS.Defs.CircularVacuumOne
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Ring.Periodic

/-! The coefficient `a = pairingOneCoef` of the pairing-one hodograph equation:
derivative, analyticity, positivity, periodicity, and the poloidal potential `pot` with
`pot' = 1/a` (the poloidal field is `∇(pot ∘ θ)`). -/

@[expose] public section

namespace QS.CircularVacuumOne

open Real
open scoped ContDiff

noncomputable section

/-! ### The coefficient -/

/-- The radius on the circle. -/
def rho0 (θ : ℝ) : ℝ := 3 + cos θ

/-- `√(ρ₀² - 1)`. -/
def root (θ : ℝ) : ℝ := √(rho0 θ ^ 2 - 1)

/-- The derivative of the coefficient, `a' = sin θ / √(ρ₀² - 1)³`. -/
def coefDeriv (θ : ℝ) : ℝ := sin θ / root θ ^ 3

theorem rho0_ge (θ : ℝ) : 2 ≤ rho0 θ := by
  simp only [rho0]; linarith [neg_one_le_cos θ]

theorem rho0_pos (θ : ℝ) : 0 < rho0 θ := by linarith [rho0_ge θ]

theorem disc_pos (θ : ℝ) : 0 < rho0 θ ^ 2 - 1 := by nlinarith [rho0_ge θ]

theorem root_pos (θ : ℝ) : 0 < root θ := Real.sqrt_pos.2 (disc_pos θ)

theorem root_sq (θ : ℝ) : root θ ^ 2 = rho0 θ ^ 2 - 1 := Real.sq_sqrt (disc_pos θ).le

theorem coef_eq (θ : ℝ) : pairingOneCoef θ = rho0 θ / root θ := rfl

theorem hasDerivAt_rho0 (θ : ℝ) : HasDerivAt rho0 (-sin θ) θ :=
  (hasDerivAt_cos θ).const_add 3

theorem hasDerivAt_root (θ : ℝ) : HasDerivAt root (-(rho0 θ * sin θ) / root θ) θ := by
  have h1 : HasDerivAt (fun x => rho0 x ^ 2 - 1) (2 * rho0 θ * -sin θ) θ := by
    have := ((hasDerivAt_rho0 θ).pow 2).sub_const 1
    simpa [pow_one] using this
  have h2 : HasDerivAt root (2 * rho0 θ * -sin θ / (2 * root θ)) θ := h1.sqrt (disc_pos θ).ne'
  convert h2 using 1
  have := (root_pos θ).ne'
  field_simp

theorem hasDerivAt_coef (θ : ℝ) : HasDerivAt pairingOneCoef (coefDeriv θ) θ := by
  have h := (hasDerivAt_rho0 θ).div (hasDerivAt_root θ) (root_pos θ).ne'
  have e : pairingOneCoef = fun x => rho0 x / root x := rfl
  rw [e]
  convert h using 1
  have hr := (root_pos θ).ne'
  have hsq := root_sq θ
  simp only [coefDeriv]
  field_simp
  linear_combination (sin θ) * hsq

theorem periodic_rho0 (θ : ℝ) : rho0 (θ + 2 * π) = rho0 θ := by
  simp [rho0, cos_add_two_pi]

theorem periodic_root (θ : ℝ) : root (θ + 2 * π) = root θ := by
  simp only [root, periodic_rho0]

theorem periodic_coef (θ : ℝ) : pairingOneCoef (θ + 2 * π) = pairingOneCoef θ := by
  simp only [coef_eq, periodic_rho0, periodic_root]

theorem periodic_coefDeriv (θ : ℝ) : coefDeriv (θ + 2 * π) = coefDeriv θ := by
  simp only [coefDeriv, periodic_root, sin_add_two_pi]

/-- `√` is analytic at positive points. -/
theorem analyticAt_sqrt {y : ℝ} (hy : 0 < y) : AnalyticAt ℝ Real.sqrt y := by
  have ha : AnalyticAt ℝ (fun x => exp (log x * (1 / 2))) y :=
    ((analyticAt_log hy).fun_mul analyticAt_const).rexp'
  apply ha.congr
  filter_upwards [Ioi_mem_nhds hy] with x hx
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]

theorem analyticAt_rho0 (θ : ℝ) : AnalyticAt ℝ rho0 θ :=
  analyticAt_const.fun_add analyticAt_cos

theorem analyticAt_root (θ : ℝ) : AnalyticAt ℝ root θ :=
  AnalyticAt.comp (f := fun x => rho0 x ^ 2 - 1) (analyticAt_sqrt (disc_pos θ))
    (((analyticAt_rho0 θ).fun_pow 2).fun_sub analyticAt_const)

theorem analyticAt_coef (θ : ℝ) : AnalyticAt ℝ pairingOneCoef θ :=
  (analyticAt_rho0 θ).fun_div (analyticAt_root θ) (root_pos θ).ne'

theorem analyticAt_coefDeriv (θ : ℝ) : AnalyticAt ℝ coefDeriv θ :=
  analyticAt_sin.fun_div ((analyticAt_root θ).fun_pow 3) (pow_pos (root_pos θ) 3).ne'

theorem contDiff_coef : ContDiff ℝ ∞ pairingOneCoef := by
  rw [contDiff_iff_contDiffAt]
  exact fun θ => (analyticAt_coef θ).contDiffAt

theorem coef_pos (θ : ℝ) : 0 < pairingOneCoef θ := by
  rw [coef_eq]; exact div_pos (rho0_pos θ) (root_pos θ)

theorem continuous_coef : Continuous pairingOneCoef := contDiff_coef.continuous

theorem coef_add_int_mul (θ : ℝ) (k : ℤ) :
    pairingOneCoef (θ + (k : ℝ) * (2 * π)) = pairingOneCoef θ := by
  have : Function.Periodic pairingOneCoef (2 * π) := periodic_coef
  exact this.int_mul k θ

/-- The poloidal potential, `pot' = 1/a`. -/
def pot (θ : ℝ) : ℝ := ∫ x in (0 : ℝ)..θ, (pairingOneCoef x)⁻¹

theorem continuous_inv_coef : Continuous fun θ => (pairingOneCoef θ)⁻¹ :=
  continuous_coef.inv₀ fun θ => (coef_pos θ).ne'

theorem hasDerivAt_pot (θ : ℝ) : HasDerivAt pot (pairingOneCoef θ)⁻¹ θ :=
  (intervalIntegral.integral_hasStrictDerivAt_right
    (continuous_inv_coef.intervalIntegrable _ _)
    (continuous_inv_coef.stronglyMeasurableAtFilter _ _)
    continuous_inv_coef.continuousAt).hasDerivAt

theorem contDiff_pot : ContDiff ℝ ∞ pot := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun θ => (hasDerivAt_pot θ).differentiableAt, ?_⟩
  rw [show deriv pot = fun θ => (pairingOneCoef θ)⁻¹ from funext fun θ => (hasDerivAt_pot θ).deriv]
  exact contDiff_coef.inv fun θ => (coef_pos θ).ne'

end

end QS.CircularVacuumOne
