module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Scalar calculations for `QS.IsodynamicJoinShear`.

The data at the join are the numbers `F₀ K P A` (strength, first integral, force coefficient,
pairing), the roots `x₀ < 0 < a < b` of the cubic in `IsodynamicJoinGeometry`, and the first
jets `Φ₁ K₁ P₁ A₁` of the strength, first integral, force coefficient and pairing in the flux
variable. Integrals over the meridian are written in the variable `t ∈ [0, π]` of
`x = (a+b)/2 + (b-a)/2 · cos t`, where all integrands are continuous.

* `ProfileRows`: the three profile equations at general strength.
* `closureIntegral`: the closure integral `I`, up to the factor `2/|P|`.
* `shearIntegral`: the derivative of the return angle, up to the factor `2/|P|`.
* Reduction to unit strength (`shearIntegral_unit`) and the orientation lemma
  (`shearIntegral_neg_KP`, ...). -/

@[expose] public section

namespace QS.JoinShear

/-- The cubic of `IsodynamicJoinGeometry` `c(r) = r F₀ - A² - r (K - P r / 2)²`. -/
noncomputable def cubic (F₀ A K P r : ℝ) : ℝ := r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2

theorem cubic_eq (F₀ A K P r : ℝ) :
    cubic F₀ A K P r = r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2 := by
  unfold cubic; rfl

/-- The meridian variable `x(t) = (a+b)/2 + (b-a)/2 · cos t`; it runs from `b` to `a`. -/
noncomputable def meridianX (a b t : ℝ) : ℝ := (a + b) / 2 + (b - a) / 2 * Real.cos t

/-- The profile equations at general strength, with `a₀ = A²` and
`a₁ = 2 A A₁`: the coefficients `q₂, q₁, q₀` vanish. -/
def ProfileRows (F₀ Φ₁ K P A K₁ P₁ A₁ : ℝ) : Prop :=
  3 / 2 * P ^ 2 - P₁ * F₀ + 1 / 2 * Φ₁ * P = 0 ∧
  -4 * K * P + 2 * K₁ * F₀ + P₁ * A ^ 2 - Φ₁ * K - A * A₁ * P = 0 ∧
  2 * K ^ 2 - 2 * A ^ 2 * K₁ - 2 * F₀ + 2 * A * A₁ * K = 0

/-- The closure integral in the variable `t`:
`∫_a^b (K - P x / 2) dx / √c = (2/|P|) · closureIntegral`. -/
noncomputable def closureIntegral (K P x₀ a b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, (K - P * meridianX a b t / 2) / Real.sqrt (meridianX a b t - x₀)

/-- The numerator of the shear integral with `A' = A₁`. -/
noncomputable def shearNumerator (F₀ Φ₁ K P A A₁ x : ℝ) : ℝ :=
  (A₁ * F₀ - Φ₁ * A / 2) * (x * F₀ - A ^ 2) + A * (A ^ 2 * P - 2 * F₀ * K)

/-- The shear integral in the variable `t`:
`Θ'(0) = (2/|P|) · shearIntegral`. -/
noncomputable def shearIntegral (F₀ Φ₁ K P A A₁ x₀ a b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, shearNumerator F₀ Φ₁ K P A A₁ (meridianX a b t) /
    ((meridianX a b t * F₀ - A ^ 2) ^ 2 * Real.sqrt (meridianX a b t - x₀))

/-! ### Reduction to unit strength -/

section Unit

variable {F₀ : ℝ}

/-- The scale `λ₀ = F₀^{-1/2}`. -/
noncomputable def unitScale (F₀ : ℝ) : ℝ := (Real.sqrt F₀)⁻¹

theorem unitScale_pos (hF₀ : 0 < F₀) : 0 < unitScale F₀ := by
  unfold unitScale; positivity

theorem unitScale_sq (hF₀ : 0 < F₀) : unitScale F₀ ^ 2 * F₀ = 1 := by
  unfold unitScale
  rw [inv_pow, Real.sq_sqrt hF₀.le]
  field_simp

/-- The rescaled cubic is `λ₀²` times the cubic. -/
theorem cubic_unit (hF₀ : 0 < F₀) (A K P r : ℝ) :
    cubic 1 (unitScale F₀ * A) (unitScale F₀ * K) (unitScale F₀ * P) r =
      unitScale F₀ ^ 2 * cubic F₀ A K P r := by
  have h := unitScale_sq hF₀
  unfold cubic
  linear_combination (-r) * h

/-- The profile equations hold at unit strength in rescaled variables
(each unit coefficient is `λ₀²` times the general one). -/
theorem profileRows_unit (hF₀ : 0 < F₀) {Φ₁ K P A K₁ P₁ A₁ : ℝ}
    (h : ProfileRows F₀ Φ₁ K P A K₁ P₁ A₁) :
    ProfileRows 1 0 (unitScale F₀ * K) (unitScale F₀ * P) (unitScale F₀ * A)
        (K₁ - Φ₁ / (2 * F₀) * K) (P₁ - Φ₁ / (2 * F₀) * P) (A₁ - Φ₁ / (2 * F₀) * A) := by
  have hl := unitScale_sq hF₀
  have hr : 2 * (Φ₁ / (2 * F₀)) * F₀ = Φ₁ := by field_simp
  set l := unitScale F₀
  set r := Φ₁ / (2 * F₀)
  obtain ⟨h2, h1, h0⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · linear_combination l ^ 2 * h2 + (-P * r + P₁) * hl + (P * l ^ 2 / 2) * hr
  · linear_combination l ^ 2 * h1 + (2 * K * r - 2 * K₁) * hl + (-K * l ^ 2) * hr
  · linear_combination l ^ 2 * h0 + 2 * hl

/-- The unit numerator in rescaled variables is `λ₀⁴` times the numerator. -/
theorem shearNumerator_unit (hF₀ : 0 < F₀) (Φ₁ K P A A₁ x : ℝ) :
    shearNumerator 1 0 (unitScale F₀ * K) (unitScale F₀ * P) (unitScale F₀ * A)
        (A₁ - Φ₁ / (2 * F₀) * A) x = unitScale F₀ ^ 4 * shearNumerator F₀ Φ₁ K P A A₁ x := by
  have hl := unitScale_sq hF₀
  have hr : 2 * (Φ₁ / (2 * F₀)) * F₀ = Φ₁ := by field_simp
  set l := unitScale F₀
  set r := Φ₁ / (2 * F₀)
  unfold shearNumerator
  linear_combination
    (-A ^ 3 * l ^ 2 * r + A ^ 2 * A₁ * l ^ 2 + 2 * A * K * l ^ 2 + A * Φ₁ * l ^ 2 * x / 2 + A * r * x -
      A₁ * F₀ * l ^ 2 * x - A₁ * x) * hl + (A ^ 3 * l ^ 4 / 2 - A * l ^ 2 * x / 2) * hr

/-- The shear integral is unchanged by the reduction to unit strength. -/
theorem shearIntegral_unit (hF₀ : 0 < F₀) (Φ₁ K P A A₁ x₀ a b : ℝ) :
    shearIntegral 1 0 (unitScale F₀ * K) (unitScale F₀ * P) (unitScale F₀ * A)
        (A₁ - Φ₁ / (2 * F₀) * A) x₀ a b = shearIntegral F₀ Φ₁ K P A A₁ x₀ a b := by
  unfold shearIntegral
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hl := unitScale_sq hF₀
  have hl0 : unitScale F₀ ≠ 0 := (unitScale_pos hF₀).ne'
  rw [shearNumerator_unit hF₀]
  have hd : meridianX a b t * 1 - (unitScale F₀ * A) ^ 2 =
      unitScale F₀ ^ 2 * (meridianX a b t * F₀ - A ^ 2) := by
    linear_combination (-meridianX a b t) * hl
  rw [hd, mul_pow, mul_assoc, ← pow_mul]
  norm_num
  exact mul_div_mul_left _ _ (pow_ne_zero 4 hl0)

/-- Closure is unchanged by the reduction to unit strength. -/
theorem closureIntegral_unit (F₀ K P x₀ a b : ℝ) :
    closureIntegral (unitScale F₀ * K) (unitScale F₀ * P) x₀ a b =
      unitScale F₀ * closureIntegral K P x₀ a b := by
  unfold closureIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [mul_div_assoc]
  ring

end Unit

/-! ### The orientation lemma (numbers only) -/

theorem cubic_neg_KP (A K P r : ℝ) : cubic 1 A (-K) (-P) r = cubic 1 A K P r := by
  unfold cubic; ring

theorem cubic_neg_A (A K P r : ℝ) : cubic 1 (-A) K P r = cubic 1 A K P r := by
  unfold cubic; ring

theorem profileRows_neg_KP {K P A K₁ P₁ A₁ : ℝ} (h : ProfileRows 1 0 K P A K₁ P₁ A₁) :
    ProfileRows 1 0 (-K) (-P) A K₁ P₁ (-A₁) := by
  obtain ⟨h2, h1, h0⟩ := h
  exact ⟨by linear_combination h2, by linear_combination h1, by linear_combination h0⟩

theorem profileRows_neg_A {K P A K₁ P₁ A₁ : ℝ} (h : ProfileRows 1 0 K P A K₁ P₁ A₁) :
    ProfileRows 1 0 K P (-A) K₁ P₁ (-A₁) := by
  obtain ⟨h2, h1, h0⟩ := h
  exact ⟨by linear_combination h2, by linear_combination h1, by linear_combination h0⟩

theorem closureIntegral_neg (K P x₀ a b : ℝ) :
    closureIntegral (-K) (-P) x₀ a b = -closureIntegral K P x₀ a b := by
  unfold closureIntegral
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

theorem shearIntegral_neg_KP (K P A A₁ x₀ a b : ℝ) :
    shearIntegral 1 0 (-K) (-P) A (-A₁) x₀ a b = -shearIntegral 1 0 K P A A₁ x₀ a b := by
  unfold shearIntegral shearNumerator
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

theorem shearIntegral_neg_A (K P A A₁ x₀ a b : ℝ) :
    shearIntegral 1 0 K P (-A) (-A₁) x₀ a b = -shearIntegral 1 0 K P A A₁ x₀ a b := by
  unfold shearIntegral shearNumerator
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

end QS.JoinShear
