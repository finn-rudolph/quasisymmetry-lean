module

public import QS.Proofs.IsodynamicJoinShearAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import QS.Lib.ChebyshevIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Nonvanishing of the shear integral in shape coordinates.

At unit strength with `P > 0`, `A > 0`, the roots `x₀ < 0 < a < b` of the cubic are
`-m v, m (1 - e), m (1 + e)`, and the shape map `𝒱` expresses `K, P, A²` by `(m, e, v)`. Along
the line `θ₀ + s θ₁` of first jets, a shape path `(m, e, v)(s)` exists by the inverse function
theorem. The claim follows from five analytic facts about two functions of `(e, v)`: the
closure function `Ĉ = W · 𝒞` and the family return angle `Θ̃`.

* `exists_shapePath` (inverse function theorem) uses Vieta's formulas at the roots
  (`unitJoin_shape`) and `D𝒱` has trivial kernel, `det = 16 e m² (1 + v - e)(1 + v + e)`
  (`shape_kernel`), so Mathlib's `ContDiffAt.localInverse` lifts the line;
* `lemmaT_shear`: the shear integral is `P/2 · DΘ̃ (e₁, v₁)`;
* `lemmaT_closure`: `DĈ (e₁, v₁) = 0` on the closure locus;
* `closureShape_deriv_v_pos`: `∂_v Ĉ > 0` on the locus;
* `shape_jacobian_pos`: `∂_e Θ̃ ∂_v Ĉ - ∂_v Θ̃ ∂_e Ĉ > 0` on the locus
  (the derivative of `Θ̃` along the locus, times `∂_v Ĉ`).

To compare the two derivatives, the shape map in polynomial form is differentiated along the
shape path (`shapePath_lin`), the unit profile rows then give three relations on
`(m₁, e₁, v₁)` (`shape_lin`, `shape_lin_e`), and each integrand derivative equals a multiple
of the integrand plus the derivative of an explicit boundary term vanishing at `0` and `π`
(`closure_pointwise` in `t`; `shear_pointwise` in the half-angle variable `θ`). The proof also
gives `e₁ ≠ 0` (`deriv_e_ne_zero`), the closure in shape coordinates (`closureShape_zero`),
and the assembly `claimD_core`. -/

@[expose] public section

namespace QS.JoinShear

open Filter Topology MeasureTheory

/-! ### Shape coordinates -/

/-- `L = (e² + v + v²/4)^{-1/2}`. -/
noncomputable def shapeL (e v : ℝ) : ℝ := (Real.sqrt (e ^ 2 + v + v ^ 2 / 4))⁻¹

/-- `K = L (1 - v/2)`. -/
noncomputable def shapeK (e v : ℝ) : ℝ := shapeL e v * (1 - v / 2)

/-- `P = 2 L / m`. -/
noncomputable def shapeP (m e v : ℝ) : ℝ := 2 * shapeL e v / m

/-- `a = A² = m L² v (1 - e²)`. -/
noncomputable def shapeA2 (m e v : ℝ) : ℝ := m * shapeL e v ^ 2 * v * (1 - e ^ 2)

/-- The closure function `Ĉ(e, v) = ∫₀^π (v + 2 e cos t)/√(1 + v + e cos t) dt`, which is
`W · 𝒞(e, v)`. At the join, closure is `Ĉ = 0` (`closureShape_zero`). -/
noncomputable def closureShape (e v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, (v + 2 * e * Real.cos t) / Real.sqrt (1 + v + e * Real.cos t)

/-- The family return angle `Θ̃(e, v) = √(v (1 - e²)) ∫₀^π dt / (u √(u + v))`,
`u = 1 + e cos t`. -/
noncomputable def returnShape (e v : ℝ) : ℝ :=
  Real.sqrt (v * (1 - e ^ 2)) *
    ∫ t in (0 : ℝ)..Real.pi, 1 / ((1 + e * Real.cos t) * Real.sqrt (1 + e * Real.cos t + v))

/-- The join data at unit strength, oriented: `P > 0`, `A > 0`, roots `x₀ < 0 < a < b` of the
cubic, the vertex `2K/P` between `a` and `b`, and `A² < a`. -/
structure UnitJoin (K P A x₀ a b : ℝ) : Prop where
  P_pos : 0 < P
  A_pos : 0 < A
  x₀_neg : x₀ < 0
  a_pos : 0 < a
  a_lt : a < 2 * K / P
  lt_b : 2 * K / P < b
  gap : A ^ 2 < a
  roots : ∀ r, cubic 1 A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b

/-- A shape path along the line `θ₀ + s θ₁`, `θ = (K, P, A²)`, `θ₁ = (K₁, P₁, 2 A A₁)`:
`C¹` functions `m, e, v` with `𝒱(m, e, v)(s) = θ₀ + s θ₁` near `s = 0`, starting at the
shape of the roots: `m = (a+b)/2`, `e = (b-a)/(b+a)`, `v = -x₀/m`. -/
structure IsShapePath (K P A K₁ P₁ A₁ x₀ a b : ℝ) (m e v : ℝ → ℝ) : Prop where
  m_smooth : ContDiffAt ℝ 1 m 0
  e_smooth : ContDiffAt ℝ 1 e 0
  v_smooth : ContDiffAt ℝ 1 v 0
  m_zero : m 0 = (a + b) / 2
  e_zero : e 0 = (b - a) / (b + a)
  v_zero : v 0 = -2 * x₀ / (a + b)
  shape : ∀ᶠ s in 𝓝 0, shapeK (e s) (v s) = K + s * K₁ ∧
    shapeP (m s) (e s) (v s) = P + s * P₁ ∧ shapeA2 (m s) (e s) (v s) = A ^ 2 + s * (2 * A * A₁)

variable {K P A K₁ P₁ A₁ x₀ a b : ℝ} {m e v : ℝ → ℝ}


theorem shape_q_pos {e v : ℝ} (he : 0 < e) (he1 : e < 1) (t : ℝ) :
    v < 1 + v + e * Real.cos t := by
  have := Real.neg_one_le_cos t
  nlinarith

/-- The `v`-derivative of the integrand of `Ĉ`. -/
noncomputable def closureShapeDv (e v t : ℝ) : ℝ :=
  1 / Real.sqrt (1 + v + e * Real.cos t) -
    (v + 2 * e * Real.cos t) /
      (2 * (1 + v + e * Real.cos t) * Real.sqrt (1 + v + e * Real.cos t))

theorem continuous_closureShape_integrand {e x : ℝ} (hq : ∀ t, 0 < 1 + x + e * Real.cos t) :
    Continuous fun t => (x + 2 * e * Real.cos t) / Real.sqrt (1 + x + e * Real.cos t) :=
  Continuous.div (by fun_prop) (by fun_prop) fun t => (Real.sqrt_pos.mpr (hq t)).ne'

theorem continuous_closureShapeDv {e x : ℝ} (hq : ∀ t, 0 < 1 + x + e * Real.cos t) :
    Continuous fun t => closureShapeDv e x t := by
  unfold closureShapeDv
  refine Continuous.sub (Continuous.div continuous_const (by fun_prop)
    fun t => (Real.sqrt_pos.mpr (hq t)).ne') (Continuous.div (by fun_prop) (by fun_prop)
    fun t => (mul_pos (mul_pos two_pos (hq t)) (Real.sqrt_pos.mpr (hq t))).ne')

/-- Differentiation of `Ĉ` in `v` under the integral sign. -/
theorem hasDerivAt_closureShape_v {e v : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v) :
    HasDerivAt (fun v' => closureShape e v') (∫ t in (0 : ℝ)..Real.pi, closureShapeDv e v t) v := by
  have hs : Set.Ioo (v / 2) (v + 1) ∈ 𝓝 v := Ioo_mem_nhds (by linarith) (by linarith)
  have hq : ∀ x ∈ Set.Ioo (v / 2) (v + 1), ∀ t, v / 2 < 1 + x + e * Real.cos t :=
    fun x hx t => by have := shape_q_pos (v := x) he he1 t; linarith [hx.1]
  have hq0 : ∀ x ∈ Set.Ioo (v / 2) (v + 1), ∀ t, 0 < 1 + x + e * Real.cos t :=
    fun x hx t => by have := hq x hx t; linarith
  have hvs : v ∈ Set.Ioo (v / 2) (v + 1) := ⟨by linarith, by linarith⟩
  have hsv : 0 < Real.sqrt (v / 2) := Real.sqrt_pos.mpr (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => (x + 2 * e * Real.cos t) / Real.sqrt (1 + x + e * Real.cos t))
    (F' := fun x t => closureShapeDv e x t)
    (bound := fun _ => 1 / Real.sqrt (v / 2) + (v + 3) / (2 * (v / 2) * Real.sqrt (v / 2)))
    hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hs] with x hx
    exact (continuous_closureShape_integrand (hq0 x hx)).aestronglyMeasurable
  · exact (continuous_closureShape_integrand (hq0 v hvs)).intervalIntegrable _ _
  · exact (continuous_closureShapeDv (hq0 v hvs)).aestronglyMeasurable
  · refine ae_of_all _ fun t _ x hx => ?_
    have hqx := hq x hx t
    have hsq : Real.sqrt (v / 2) ≤ Real.sqrt (1 + x + e * Real.cos t) := Real.sqrt_le_sqrt hqx.le
    have hsq0 : 0 < Real.sqrt (1 + x + e * Real.cos t) := hsv.trans_le hsq
    have h1 : 1 / Real.sqrt (1 + x + e * Real.cos t) ≤ 1 / Real.sqrt (v / 2) :=
      one_div_le_one_div_of_le hsv hsq
    have hc1 := Real.neg_one_le_cos t
    have hc2 := Real.cos_le_one t
    have hnum : |x + 2 * e * Real.cos t| ≤ v + 3 := by
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
    have hden : 2 * (v / 2) * Real.sqrt (v / 2) ≤
        2 * (1 + x + e * Real.cos t) * Real.sqrt (1 + x + e * Real.cos t) :=
      mul_le_mul (by linarith) hsq hsv.le (by linarith)
    have h2 : |x + 2 * e * Real.cos t| /
        (2 * (1 + x + e * Real.cos t) * Real.sqrt (1 + x + e * Real.cos t)) ≤
          (v + 3) / (2 * (v / 2) * Real.sqrt (v / 2)) :=
      div_le_div₀ (by linarith [abs_nonneg (x + 2 * e * Real.cos t)]) hnum (by positivity) hden
    rw [Real.norm_eq_abs]
    unfold closureShapeDv
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_pos (by positivity)]; exact h1
    · rw [abs_div, abs_of_pos (a := 2 * (1 + x + e * Real.cos t) *
        Real.sqrt (1 + x + e * Real.cos t)) (mul_pos (mul_pos two_pos (by linarith)) hsq0)]
      exact h2
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun t _ x hx => ?_
    have hqx := hq0 x hx t
    have hS0 : 0 < Real.sqrt (1 + x + e * Real.cos t) := Real.sqrt_pos.mpr hqx
    have hn : HasDerivAt (fun x => x + 2 * e * Real.cos t) 1 x := (hasDerivAt_id x).add_const _
    have hd0 : HasDerivAt (fun x => 1 + x + e * Real.cos t) 1 x :=
      ((hasDerivAt_id x).const_add 1).add_const _
    have h := hn.div (hd0.sqrt hqx.ne') hS0.ne'
    refine h.congr_deriv ?_
    have hS2 : Real.sqrt (1 + x + e * Real.cos t) ^ 2 = 1 + x + e * Real.cos t :=
      Real.sq_sqrt hqx.le
    unfold closureShapeDv
    set S := Real.sqrt (1 + x + e * Real.cos t)
    rw [← hS2]
    field_simp

/-- On the closure locus, `∂_v Ĉ ≥ W > 0`. Chebyshev's inequality with the
weight `(1 + v + e cos t)^{-1/2}` for `v + 2e cos t` (increasing in `cos t`) and
`1/(1 + v + e cos t)` (decreasing). -/
theorem closureShape_deriv_v_pos {e v : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v)
    (hcl : closureShape e v = 0) : 0 < deriv (fun v' => closureShape e v') v := by
  rw [(hasDerivAt_closureShape_v he he1 hv).deriv]
  have hq : ∀ t, 0 < 1 + v + e * Real.cos t := fun t => (shape_q_pos he he1 t).trans' hv
  set w : ℝ → ℝ := fun t => 1 / Real.sqrt (1 + v + e * Real.cos t)
  set g : ℝ → ℝ := fun t => v + 2 * e * Real.cos t
  set k : ℝ → ℝ := fun t => 1 / (1 + v + e * Real.cos t)
  have hwc : Continuous w :=
    Continuous.div continuous_const (by fun_prop) fun t => (Real.sqrt_pos.mpr (hq t)).ne'
  have hgc : Continuous g := by fun_prop
  have hkc : Continuous k := Continuous.div continuous_const (by fun_prop) fun t => (hq t).ne'
  have hpt : ∀ t, closureShapeDv e v t = w t - 1 / 2 * (w t * (g t * k t)) := fun t => by
    have := hq t
    have := Real.sqrt_pos.mpr (hq t)
    simp only [w, g, k, closureShapeDv]
    field_simp
  have hwg : ∫ t in (0 : ℝ)..Real.pi, w t * g t = 0 := by
    refine Eq.trans ?_ hcl
    unfold closureShape
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [w, g]
    ring
  have hcheb := intervalIntegral_weight_mul_le_of_opposite Real.pi_pos.le hwc.continuousOn
    hgc.continuousOn hkc.continuousOn (fun t _ => by simp only [w]; positivity)
    (fun s _ t _ => by
      have hs := hq s
      have ht := hq t
      have : (g s - g t) * (k s - k t) =
          -(2 * e ^ 2 * (Real.cos s - Real.cos t) ^ 2) /
            ((1 + v + e * Real.cos s) * (1 + v + e * Real.cos t)) := by
        simp only [g, k]
        field_simp
        ring
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.cos s - Real.cos t)])
        (by positivity))
  rw [hwg, zero_mul] at hcheb
  have hW : 0 < ∫ t in (0 : ℝ)..Real.pi, w t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hwc.intervalIntegrable _ _)
      (fun t _ => by simp only [w]; exact div_pos one_pos (Real.sqrt_pos.mpr (hq t))) Real.pi_pos
  have hneg : ∫ t in (0 : ℝ)..Real.pi, w t * (g t * k t) ≤ 0 := by
    by_contra hc
    linarith [mul_pos hW (lt_of_not_ge hc)]
  have hc2 : Continuous fun t => 1 / 2 * (w t * (g t * k t)) :=
    continuous_const.mul (hwc.mul (hgc.mul hkc))
  rw [intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_sub
    (hwc.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  linarith

/-! ### The Jacobian in the angle `ϑ` of the half-angle substitution -/

/-- `u` as a function of the eccentric angle: `U(e, ϑ) = (1 - e²)/(1 - e cos ϑ)`. -/
noncomputable def angleU (e θ : ℝ) : ℝ := (1 - e ^ 2) / (1 - e * Real.cos θ)

/-- `∂_e U`. -/
noncomputable def angleUe (e θ : ℝ) : ℝ :=
  (-2 * e * (1 - e * Real.cos θ) + (1 - e ^ 2) * Real.cos θ) / (1 - e * Real.cos θ) ^ 2

/-- The integrand of `Θ̃` after the half-angle substitution, `(1 + U/v)^{-1/2}`. -/
noncomputable def angleR (e v θ : ℝ) : ℝ := Real.sqrt v / Real.sqrt (v + angleU e θ)

/-- `∂_e` of `angleR`. -/
noncomputable def angleRe (e v θ : ℝ) : ℝ :=
  -(Real.sqrt v / 2) * angleUe e θ /
    ((v + angleU e θ) * Real.sqrt (v + angleU e θ))

/-- `∂_v` of `angleR`. -/
noncomputable def angleRv (e v θ : ℝ) : ℝ :=
  angleU e θ / (2 * Real.sqrt v * ((v + angleU e θ) * Real.sqrt (v + angleU e θ)))

/-- The `e`-derivative of the integrand of `Ĉ`. -/
noncomputable def closureShapeDe (e v t : ℝ) : ℝ :=
  2 * Real.cos t / Real.sqrt (1 + v + e * Real.cos t) -
    (v + 2 * e * Real.cos t) * Real.cos t /
      (2 * (1 + v + e * Real.cos t) * Real.sqrt (1 + v + e * Real.cos t))

theorem continuous_closureShapeDe {e x : ℝ} (hq : ∀ t, 0 < 1 + x + e * Real.cos t) :
    Continuous fun t => closureShapeDe e x t := by
  unfold closureShapeDe
  refine Continuous.sub (Continuous.div (by fun_prop) (by fun_prop)
    fun t => (Real.sqrt_pos.mpr (hq t)).ne') (Continuous.div (by fun_prop) (by fun_prop)
    fun t => (mul_pos (mul_pos two_pos (hq t)) (Real.sqrt_pos.mpr (hq t))).ne')

/-- Differentiation of `Ĉ` in `e` under the integral sign. -/
theorem hasDerivAt_closureShape_e {e v : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v) :
    HasDerivAt (fun e' => closureShape e' v) (∫ t in (0 : ℝ)..Real.pi, closureShapeDe e v t) e := by
  have hs : Set.Ioo (e / 2) ((1 + e) / 2) ∈ 𝓝 e := Ioo_mem_nhds (by linarith) (by linarith)
  have hmem : ∀ x ∈ Set.Ioo (e / 2) ((1 + e) / 2), 0 < x ∧ x < 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hq : ∀ x ∈ Set.Ioo (e / 2) ((1 + e) / 2), ∀ t, v < 1 + v + x * Real.cos t :=
    fun x hx t => shape_q_pos (hmem x hx).1 (hmem x hx).2 t
  have hq0 : ∀ x ∈ Set.Ioo (e / 2) ((1 + e) / 2), ∀ t, 0 < 1 + v + x * Real.cos t :=
    fun x hx t => hv.trans (hq x hx t)
  have hes : e ∈ Set.Ioo (e / 2) ((1 + e) / 2) := ⟨by linarith, by linarith⟩
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hcont : ∀ x ∈ Set.Ioo (e / 2) ((1 + e) / 2),
      Continuous fun t => (v + 2 * x * Real.cos t) / Real.sqrt (1 + v + x * Real.cos t) :=
    fun x hx => Continuous.div (by fun_prop) (by fun_prop)
      fun t => (Real.sqrt_pos.mpr (hq0 x hx t)).ne'
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => (v + 2 * x * Real.cos t) / Real.sqrt (1 + v + x * Real.cos t))
    (F' := fun x t => closureShapeDe x v t)
    (bound := fun _ => 2 / Real.sqrt v + (v + 2) / (2 * v * Real.sqrt v))
    hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hs] with x hx
    exact (hcont x hx).aestronglyMeasurable
  · exact (hcont e hes).intervalIntegrable _ _
  · exact (continuous_closureShapeDe (hq0 e hes)).aestronglyMeasurable
  · refine MeasureTheory.ae_of_all _ fun t _ x hx => ?_
    obtain ⟨hx0, hx1⟩ := hmem x hx
    have hqx := hq x hx t
    have hsq : Real.sqrt v ≤ Real.sqrt (1 + v + x * Real.cos t) := Real.sqrt_le_sqrt hqx.le
    have hsq0 : 0 < Real.sqrt (1 + v + x * Real.cos t) := hsv.trans_le hsq
    have hc1 := Real.neg_one_le_cos t
    have hc2 := Real.cos_le_one t
    have hcos : |Real.cos t| ≤ 1 := abs_le.mpr ⟨hc1, hc2⟩
    have h1 : |2 * Real.cos t / Real.sqrt (1 + v + x * Real.cos t)| ≤ 2 / Real.sqrt v := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos hsq0]
      exact div_le_div₀ (by norm_num) (by linarith) hsv hsq
    have hnum : |(v + 2 * x * Real.cos t) * Real.cos t| ≤ v + 2 := by
      rw [abs_mul]
      have : |v + 2 * x * Real.cos t| ≤ v + 2 := by
        rw [abs_le]; constructor <;> nlinarith
      calc |v + 2 * x * Real.cos t| * |Real.cos t| ≤ (v + 2) * 1 :=
            mul_le_mul this hcos (abs_nonneg _) (by linarith)
        _ = v + 2 := mul_one _
    have hden : 2 * v * Real.sqrt v ≤
        2 * (1 + v + x * Real.cos t) * Real.sqrt (1 + v + x * Real.cos t) :=
      mul_le_mul (by linarith) hsq hsv.le (by linarith)
    have h2 : |(v + 2 * x * Real.cos t) * Real.cos t /
        (2 * (1 + v + x * Real.cos t) * Real.sqrt (1 + v + x * Real.cos t))| ≤
          (v + 2) / (2 * v * Real.sqrt v) := by
      rw [abs_div, abs_of_pos (a := 2 * (1 + v + x * Real.cos t) *
        Real.sqrt (1 + v + x * Real.cos t)) (mul_pos (mul_pos two_pos (by linarith)) hsq0)]
      exact div_le_div₀ (by linarith) hnum (by positivity) hden
    rw [Real.norm_eq_abs]
    unfold closureShapeDe
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  · exact intervalIntegrable_const
  · refine MeasureTheory.ae_of_all _ fun t _ x hx => ?_
    have hqx := hq0 x hx t
    have hS0 : 0 < Real.sqrt (1 + v + x * Real.cos t) := Real.sqrt_pos.mpr hqx
    have hn : HasDerivAt (fun x => v + 2 * x * Real.cos t) (2 * Real.cos t) x :=
      ((((hasDerivAt_id x).const_mul 2).mul_const (Real.cos t)).const_add v).congr_deriv
        (by simp)
    have hd0 : HasDerivAt (fun x => 1 + v + x * Real.cos t) (Real.cos t) x :=
      (((hasDerivAt_id x).mul_const (Real.cos t)).const_add (1 + v)).congr_deriv (by simp)
    have h := hn.div (hd0.sqrt hqx.ne') hS0.ne'
    refine h.congr_deriv ?_
    have hS2 : Real.sqrt (1 + v + x * Real.cos t) ^ 2 = 1 + v + x * Real.cos t :=
      Real.sq_sqrt hqx.le
    unfold closureShapeDe
    set S := Real.sqrt (1 + v + x * Real.cos t)
    rw [← hS2]
    field_simp

/-- On the closure locus the derivative of `Ĉ` along the ray `(λe, λv)` is negative,
`e ∂_e Ĉ + v ∂_v Ĉ < 0`. Pointwise, `e ∂_e + v ∂_v` of the integrand is
`½(1 + 1/q*) (v + 2e cos t)/√q - (e cos t + v/2)²/(q* q √q)` with `q = 1 + v + e cos t` and
`q* = 1 + v/2`; the first term integrates to `Ĉ = 0`, and the second is positive on
`(0, π/2)`. -/
theorem closureShape_scaling_neg {e v : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v)
    (hcl : closureShape e v = 0) :
    e * deriv (fun e' => closureShape e' v) e + v * deriv (fun v' => closureShape e v') v < 0 := by
  rw [(hasDerivAt_closureShape_e he he1 hv).deriv, (hasDerivAt_closureShape_v he he1 hv).deriv]
  have hq : ∀ t, 0 < 1 + v + e * Real.cos t := fun t => hv.trans (shape_q_pos he he1 t)
  have hqs : 0 < 1 + v / 2 := by linarith
  set Fn : ℝ → ℝ := fun t => (e * Real.cos t + v / 2) ^ 2 /
    ((1 + v / 2) * ((1 + v + e * Real.cos t) * Real.sqrt (1 + v + e * Real.cos t))) with hFn
  set Gn : ℝ → ℝ := fun t => (v + 2 * e * Real.cos t) / Real.sqrt (1 + v + e * Real.cos t)
    with hGn
  have hFc : Continuous Fn := Continuous.div (by fun_prop) (by fun_prop) fun t =>
    (mul_pos hqs (mul_pos (hq t) (Real.sqrt_pos.mpr (hq t)))).ne'
  have hGc : Continuous Gn := Continuous.div (by fun_prop) (by fun_prop) fun t =>
    (Real.sqrt_pos.mpr (hq t)).ne'
  have hpt : ∀ t, e * closureShapeDe e v t + v * closureShapeDv e v t =
      1 / 2 * (1 + 1 / (1 + v / 2)) * Gn t - Fn t := fun t => by
    have := hq t
    have := Real.sqrt_pos.mpr (hq t)
    simp only [hFn, hGn, closureShapeDe, closureShapeDv]
    field_simp
    ring
  have hDe := continuous_closureShapeDe (hq)
  have hDv := continuous_closureShapeDv (hq)
  have hc1 : Continuous fun t => e * closureShapeDe e v t := continuous_const.mul hDe
  have hc2 : Continuous fun t => v * closureShapeDv e v t := continuous_const.mul hDv
  have hc3 : Continuous fun t => 1 / 2 * (1 + 1 / (1 + v / 2)) * Gn t := continuous_const.mul hGc
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_congr (fun t _ => hpt t),
    intervalIntegral.integral_sub (hc3.intervalIntegrable _ _) (hFc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hG0 : ∫ t in (0 : ℝ)..Real.pi, Gn t = 0 := hcl
  rw [hG0, mul_zero, zero_sub, neg_neg_iff_pos]
  -- `∫ Fn > 0`: positive on `(0, π/2)`, nonnegative on `[π/2, π]`
  have hFn0 : ∀ t, 0 ≤ Fn t := fun t => by
    simp only [hFn]
    have := hq t
    positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
    (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)]
  have hpos : 0 < ∫ t in (0 : ℝ)..Real.pi / 2, Fn t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hFc.intervalIntegrable _ _)
      (fun t ht => by
        have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
        simp only [hFn]
        have := hq t
        have : 0 < e * Real.cos t + v / 2 := by positivity
        positivity) (by linarith [Real.pi_pos])
  have hnn : 0 ≤ ∫ t in Real.pi / 2..Real.pi, Fn t :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ => hFn0 t
  linarith

/-- `∂_e log U ≤ 1/(1+e)`, with equality only at `cos ϑ = 1`. -/
theorem angleUe_le {e : ℝ} (he : 0 < e) (he1 : e < 1) (θ : ℝ) :
    angleUe e θ ≤ angleU e θ / (1 + e) := by
  have hc := Real.cos_le_one θ
  have hc' := Real.neg_one_le_cos θ
  have hd : 0 < 1 - e * Real.cos θ := by nlinarith
  unfold angleUe angleU
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (-2 * e * (1 - e * Real.cos θ) + (1 - e ^ 2) * Real.cos θ) *
      ((1 - e * Real.cos θ) * (1 + e)) - (1 - e ^ 2) * (1 - e * Real.cos θ) ^ 2 =
        (1 - e * Real.cos θ) * (1 + e) ^ 2 * (Real.cos θ - 1) := by ring
  have : (1 - e * Real.cos θ) * (1 + e) ^ 2 * (Real.cos θ - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

theorem angleU_pos {e : ℝ} (he : 0 < e) (he1 : e < 1) (θ : ℝ) : 0 < angleU e θ := by
  have hc := Real.cos_le_one θ
  have hc' := Real.neg_one_le_cos θ
  have hd : 0 < 1 - e * Real.cos θ := by nlinarith
  unfold angleU
  have : 0 < 1 - e ^ 2 := by nlinarith
  positivity

theorem continuous_angleU {e : ℝ} (he : 0 < e) (he1 : e < 1) : Continuous (angleU e) := by
  have hd : ∀ θ, 0 < 1 - e * Real.cos θ := fun θ => by
    have hc := Real.cos_le_one θ; have hc' := Real.neg_one_le_cos θ; nlinarith
  unfold angleU
  exact Continuous.div continuous_const (by fun_prop) fun θ => (hd θ).ne'

theorem continuous_angleUe {e : ℝ} (he : 0 < e) (he1 : e < 1) : Continuous (angleUe e) := by
  have hd : ∀ θ, 0 < 1 - e * Real.cos θ := fun θ => by
    have hc := Real.cos_le_one θ; have hc' := Real.neg_one_le_cos θ; nlinarith
  unfold angleUe
  exact Continuous.div (by fun_prop) (by fun_prop) fun θ => (pow_pos (hd θ) 2).ne'

theorem angleU_le_two {e : ℝ} (he : 0 < e) (he1 : e < 1) (θ : ℝ) : angleU e θ ≤ 2 := by
  have hc := Real.neg_one_le_cos θ
  have hc' := Real.cos_le_one θ
  have hd : 1 - e ≤ 1 - e * Real.cos θ := by nlinarith
  unfold angleU
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem continuous_angleR {e x : ℝ} (he : 0 < e) (he1 : e < 1) (hx : 0 < x) :
    Continuous (angleR e x) := by
  have hU := angleU_pos he he1
  have hUc := continuous_angleU he he1
  unfold angleR
  exact Continuous.div continuous_const (by fun_prop)
    fun θ => (Real.sqrt_pos.mpr (by linarith [hU θ])).ne'

theorem continuous_angleRv {e x : ℝ} (he : 0 < e) (he1 : e < 1) (hx : 0 < x) :
    Continuous (angleRv e x) := by
  have hU := angleU_pos he he1
  have hUc := continuous_angleU he he1
  have hsU : ∀ θ, 0 < Real.sqrt (x + angleU e θ) := fun θ =>
    Real.sqrt_pos.mpr (by linarith [hU θ])
  unfold angleRv
  exact Continuous.div hUc (by fun_prop) fun θ =>
    (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hx))
      (mul_pos (by linarith [hU θ]) (hsU θ))).ne'

theorem continuous_angleRe {e x : ℝ} (he : 0 < e) (he1 : e < 1) (hx : 0 < x) :
    Continuous (angleRe e x) := by
  have hU := angleU_pos he he1
  have hUc := continuous_angleU he he1
  have hUec := continuous_angleUe he he1
  have hsU : ∀ θ, 0 < Real.sqrt (x + angleU e θ) := fun θ =>
    Real.sqrt_pos.mpr (by linarith [hU θ])
  unfold angleRe
  exact Continuous.div (continuous_const.mul hUec) (by fun_prop) fun θ =>
    (mul_pos (by linarith [hU θ]) (hsU θ)).ne'

/-- Differentiation of the angle form of `Θ̃` in `v` under the integral sign. -/
theorem hasDerivAt_angle_v {e v : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v) :
    HasDerivAt (fun v' => ∫ θ in (0 : ℝ)..Real.pi, angleR e v' θ)
      (∫ θ in (0 : ℝ)..Real.pi, angleRv e v θ) v := by
  have hU := angleU_pos he he1
  have hs : Set.Ioi (v / 2) ∈ 𝓝 v := Ioi_mem_nhds (by linarith)
  have hsv : 0 < Real.sqrt (v / 2) := Real.sqrt_pos.mpr (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x θ => angleR e x θ) (F' := fun x θ => angleRv e x θ)
    (bound := fun _ => 2 / (2 * Real.sqrt (v / 2) * ((v / 2) * Real.sqrt (v / 2))))
    hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hs] with x hx
    have hx' : v / 2 < x := hx
    exact (continuous_angleR he he1 (by linarith)).aestronglyMeasurable
  · exact (continuous_angleR he he1 hv).intervalIntegrable _ _
  · exact (continuous_angleRv he he1 hv).aestronglyMeasurable
  · refine MeasureTheory.ae_of_all _ fun θ _ x hx => ?_
    have hx' : v / 2 < x := hx
    have hUθ := hU θ
    have h1 : Real.sqrt (v / 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx'.le
    have h3 : v / 2 ≤ x + angleU e θ := by linarith
    have h2 : Real.sqrt (v / 2) ≤ Real.sqrt (x + angleU e θ) := Real.sqrt_le_sqrt h3
    have hden : 0 < 2 * Real.sqrt x * ((x + angleU e θ) * Real.sqrt (x + angleU e θ)) :=
      mul_pos (mul_pos two_pos (hsv.trans_le h1)) (mul_pos (by linarith) (hsv.trans_le h2))
    rw [Real.norm_eq_abs]
    unfold angleRv
    rw [abs_of_pos (div_pos hUθ hden)]
    exact div_le_div₀ (by norm_num) (angleU_le_two he he1 θ) (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul h3 h2 hsv.le
        (by linarith)) (by positivity) (by positivity))
  · exact intervalIntegrable_const
  · refine MeasureTheory.ae_of_all _ fun θ _ x hx => ?_
    have hx' : 0 < x := by have : v / 2 < x := hx; linarith
    have hq : 0 < x + angleU e θ := by linarith [hU θ]
    have hn := Real.hasDerivAt_sqrt hx'.ne'
    have hd := ((hasDerivAt_id x).add_const (angleU e θ)).sqrt hq.ne'
    refine (hn.div hd (Real.sqrt_pos.mpr hq).ne').congr_deriv ?_
    have hS2 : Real.sqrt (x + angleU e θ) ^ 2 = x + angleU e θ := Real.sq_sqrt hq.le
    have hT2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx'.le
    have hS0 := Real.sqrt_pos.mpr hq
    have hT0 := Real.sqrt_pos.mpr hx'
    unfold angleRv
    simp only [id]
    set S := Real.sqrt (x + angleU e θ)
    set T := Real.sqrt x
    rw [← hS2]
    field_simp
    linear_combination hS2 - hT2

/-- Differentiation of the angle form of `Θ̃` in `e` under the integral sign. -/
theorem hasDerivAt_angle_e {e v : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v) :
    HasDerivAt (fun e' => ∫ θ in (0 : ℝ)..Real.pi, angleR e' v θ)
      (∫ θ in (0 : ℝ)..Real.pi, angleRe e v θ) e := by
  set e₁ := (1 + e) / 2
  have he₁ : e₁ < 1 := by simp only [e₁]; linarith
  have hs : Set.Ioo (e / 2) e₁ ∈ 𝓝 e := Ioo_mem_nhds (by linarith) (by simp only [e₁]; linarith)
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hmem : ∀ x ∈ Set.Ioo (e / 2) e₁, 0 < x ∧ x < 1 := fun x hx =>
    ⟨by linarith [hx.1], hx.2.trans he₁⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x θ => angleR x v θ) (F' := fun x θ => angleRe x v θ)
    (bound := fun _ => Real.sqrt v / 2 * (5 / (1 - e₁) ^ 2) / (v * Real.sqrt v))
    hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hs] with x hx
    exact (continuous_angleR (hmem x hx).1 (hmem x hx).2 hv).aestronglyMeasurable
  · exact (continuous_angleR he he1 hv).intervalIntegrable _ _
  · exact (continuous_angleRe he he1 hv).aestronglyMeasurable
  · refine MeasureTheory.ae_of_all _ fun θ _ x hx => ?_
    obtain ⟨hx0, hx1⟩ := hmem x hx
    have hxe : x < e₁ := hx.2
    have hU := angleU_pos hx0 hx1 θ
    have hc := Real.neg_one_le_cos θ
    have hc' := Real.cos_le_one θ
    have hd : 1 - e₁ < 1 - x * Real.cos θ := by nlinarith
    have hd0 : 0 < 1 - e₁ := by linarith
    have hnum : |-2 * x * (1 - x * Real.cos θ) + (1 - x ^ 2) * Real.cos θ| ≤ 5 := by
      rw [abs_le]; constructor <;> nlinarith [mul_pos hx0 hx0]
    have hUe : |angleUe x θ| ≤ 5 / (1 - e₁) ^ 2 := by
      unfold angleUe
      rw [abs_div, abs_of_pos (pow_pos (hd0.trans hd) 2)]
      exact div_le_div₀ (by norm_num) hnum (by positivity)
        (pow_le_pow_left₀ hd0.le hd.le 2)
    have hq : v ≤ v + angleU x θ := by linarith
    have hsq : Real.sqrt v ≤ Real.sqrt (v + angleU x θ) := Real.sqrt_le_sqrt hq
    have hden : 0 < (v + angleU x θ) * Real.sqrt (v + angleU x θ) :=
      mul_pos (by linarith) (hsv.trans_le hsq)
    rw [Real.norm_eq_abs]
    unfold angleRe
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.sqrt v / 2),
      abs_of_pos hden]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hUe (by positivity))
      (by positivity) (mul_le_mul hq hsq hsv.le (by linarith))
  · exact intervalIntegrable_const
  · refine MeasureTheory.ae_of_all _ fun θ _ x hx => ?_
    obtain ⟨hx0, hx1⟩ := hmem x hx
    have hU := angleU_pos hx0 hx1 θ
    have hc := Real.neg_one_le_cos θ
    have hc' := Real.cos_le_one θ
    have hd : 0 < 1 - x * Real.cos θ := by nlinarith
    have hq : 0 < v + angleU x θ := by linarith
    have hUd : HasDerivAt (fun x => angleU x θ) (angleUe x θ) x := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
        exact ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv (by simp)
      have h2 : HasDerivAt (fun x : ℝ => 1 - x * Real.cos θ) (-Real.cos θ) x := by
        exact (((hasDerivAt_id x).mul_const (Real.cos θ)).const_sub 1).congr_deriv (by simp)
      refine (h1.div h2 hd.ne').congr_deriv ?_
      unfold angleUe
      ring
    have hd' := (hUd.const_add v).sqrt hq.ne'
    refine ((hasDerivAt_const x (Real.sqrt v)).div hd' (Real.sqrt_pos.mpr hq).ne').congr_deriv ?_
    have hS2 : Real.sqrt (v + angleU x θ) ^ 2 = v + angleU x θ := Real.sq_sqrt hq.le
    have hS0 := Real.sqrt_pos.mpr hq
    unfold angleRe
    set S := Real.sqrt (v + angleU x θ)
    rw [← hS2]
    field_simp
    ring

/-- The substitution map, `t(ϑ) = arccos ((cos ϑ - e)/(1 - e cos ϑ))`, has derivative
`√(1 - e²)/(1 - e cos ϑ)` on `(0, π)`. -/
theorem hasDerivAt_halfAngle {e θ : ℝ} (he : 0 < e) (he1 : e < 1) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun θ => Real.arccos ((Real.cos θ - e) / (1 - e * Real.cos θ)))
      (Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos θ)) θ := by
  have hc := Real.cos_le_one θ
  have hc' := Real.neg_one_le_cos θ
  have hd : 0 < 1 - e * Real.cos θ := by nlinarith
  have he2 : 0 < 1 - e ^ 2 := by nlinarith
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hc1 : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
    rwa [Real.cos_zero] at this
  have hc2 : -1 < Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
    rwa [Real.cos_pi] at this
  have hyne1 : (Real.cos θ - e) / (1 - e * Real.cos θ) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hd.ne']; intro h; nlinarith
  have hyne2 : (Real.cos θ - e) / (1 - e * Real.cos θ) ≠ -1 := by
    rw [Ne, div_eq_iff hd.ne']; intro h; nlinarith
  have hyd : HasDerivAt (fun θ => (Real.cos θ - e) / (1 - e * Real.cos θ))
      (-(Real.sin θ) * (1 - e ^ 2) / (1 - e * Real.cos θ) ^ 2) θ := by
    have h1 : HasDerivAt (fun θ => Real.cos θ - e) (-Real.sin θ) θ :=
      (Real.hasDerivAt_cos θ).sub_const e
    have h2 : HasDerivAt (fun θ => 1 - e * Real.cos θ) (e * Real.sin θ) θ :=
      (((Real.hasDerivAt_cos θ).const_mul e).const_sub 1).congr_deriv (by ring)
    refine (h1.div h2 hd.ne').congr_deriv ?_
    field_simp
    ring
  refine ((Real.hasDerivAt_arccos hyne2 hyne1).comp θ hyd).congr_deriv ?_
  have h1y : 1 - ((Real.cos θ - e) / (1 - e * Real.cos θ)) ^ 2 =
      (1 - e ^ 2) * (Real.sin θ / (1 - e * Real.cos θ)) ^ 2 := by
    have hd2 : (1 - e * Real.cos θ) ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
    rw [div_pow, div_pow, Real.sin_sq, eq_comm, mul_div_assoc', div_eq_iff hd2,
      sub_mul 1 ((Real.cos θ - e) ^ 2 / (1 - e * Real.cos θ) ^ 2), div_mul_cancel₀ _ hd2]
    ring
  rw [h1y, Real.sqrt_mul he2.le, Real.sqrt_sq (div_pos hs hd).le]
  have hse : Real.sqrt (1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt he2.le
  have hse0 : 0 < Real.sqrt (1 - e ^ 2) := Real.sqrt_pos.mpr he2
  set S := Real.sqrt (1 - e ^ 2)
  rw [← hse]
  field_simp

/-- The half-angle substitution `tan(ϑ/2) = √((1-e)/(1+e)) tan(t/2)`, with
`dϑ = √(1-e²) dt/u` and `u = U(e, ϑ)` gives `Θ̃(e, v) = ∫₀^π (1 + U/v)^{-1/2} dϑ`. -/
theorem returnShape_eq_angle {e v : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v) :
    returnShape e v = ∫ θ in (0 : ℝ)..Real.pi, angleR e v θ := by
  have hd : ∀ θ, 0 < 1 - e * Real.cos θ := fun θ => by
    have hc := Real.cos_le_one θ; have hc' := Real.neg_one_le_cos θ; nlinarith
  have hu : ∀ t, 0 < 1 + e * Real.cos t := fun t => by
    have hc := Real.cos_le_one t; have hc' := Real.neg_one_le_cos t; nlinarith
  have he2 : 0 < 1 - e ^ 2 := by nlinarith
  have hy1 : ∀ θ, -1 ≤ (Real.cos θ - e) / (1 - e * Real.cos θ) ∧
      (Real.cos θ - e) / (1 - e * Real.cos θ) ≤ 1 := fun θ => by
    have hc := Real.cos_le_one θ; have hc' := Real.neg_one_le_cos θ
    constructor
    · rw [le_div_iff₀ (hd θ)]; nlinarith
    · rw [div_le_iff₀ (hd θ)]; nlinarith
  have hyc : Continuous fun θ => (Real.cos θ - e) / (1 - e * Real.cos θ) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ => (hd θ).ne'
  have hfc : Continuous fun θ => Real.arccos ((Real.cos θ - e) / (1 - e * Real.cos θ)) :=
    Real.continuous_arccos.comp hyc
  have hf'c : Continuous fun θ => Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos θ) :=
    Continuous.div continuous_const (by fun_prop) fun θ => (hd θ).ne'
  have hgc : Continuous fun t => Real.sqrt (v * (1 - e ^ 2)) *
      (1 / ((1 + e * Real.cos t) * Real.sqrt (1 + e * Real.cos t + v))) :=
    continuous_const.mul (Continuous.div continuous_const (by fun_prop) fun t =>
      (mul_pos (hu t) (Real.sqrt_pos.mpr (by linarith [hu t]))).ne')
  have hsub := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := Real.pi)
    hfc.continuousOn (fun θ hθ => by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact (hasDerivAt_halfAngle he he1 hθ).hasDerivWithinAt) hf'c.continuousOn hgc.continuousOn
  have hf0 : Real.arccos ((Real.cos 0 - e) / (1 - e * Real.cos 0)) = 0 := by
    rw [Real.cos_zero, mul_one, div_self (by linarith), Real.arccos_one]
  have hfπ : Real.arccos ((Real.cos Real.pi - e) / (1 - e * Real.cos Real.pi)) = Real.pi := by
    rw [Real.cos_pi, show (1 : ℝ) - e * -1 = 1 + e by ring, show (-1 : ℝ) - e = -(1 + e) by ring,
      neg_div, div_self (by linarith), Real.arccos_neg_one]
  simp only [Function.comp, hf0, hfπ] at hsub
  unfold returnShape
  rw [← intervalIntegral.integral_const_mul, ← hsub]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Real.cos_arccos (hy1 θ).1 (hy1 θ).2]
  have hdθ := (hd θ).ne'
  have hU : 1 + e * ((Real.cos θ - e) / (1 - e * Real.cos θ)) = angleU e θ := by
    unfold angleU; field_simp; ring
  rw [hU, add_comm (angleU e θ) v]
  have hUp := angleU_pos he he1 θ
  have hUd : angleU e θ * (1 - e * Real.cos θ) = 1 - e ^ 2 := by
    unfold angleU; field_simp
  have hse : Real.sqrt (1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt he2.le
  have hsq0 : 0 < Real.sqrt (v + angleU e θ) := Real.sqrt_pos.mpr (by linarith)
  unfold angleR
  rw [Real.sqrt_mul hv.le]
  have := hd θ
  field_simp
  rw [hse, hUd]

/-- Along the closure locus `v = v(e)` the family return angle increases, `d/de Θ̃(e, v(e)) > 0`;
multiplied by `∂_v Ĉ > 0` this is the Jacobian below. Proof: in the angle form,
`∂_v Ĉ · ∂_e R - ∂_e Ĉ · ∂_v R` is a positive multiple of `-∂_e Ĉ - v ∂_v Ĉ ∂_e log U`, and
`-∂_e Ĉ > v ∂_v Ĉ / e` (`closureShape_scaling_neg`) while `∂_e log U ≤ 1/(1+e)`. -/
theorem shape_jacobian_pos {e v : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v)
    (hcl : closureShape e v = 0) :
    0 < deriv (fun e' => returnShape e' v) e * deriv (fun v' => closureShape e v') v -
      deriv (fun v' => returnShape e v') v * deriv (fun e' => closureShape e' v) e := by
  have hΘe : deriv (fun e' => returnShape e' v) e = ∫ θ in (0 : ℝ)..Real.pi, angleRe e v θ := by
    rw [← (hasDerivAt_angle_e he he1 hv).deriv]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds he he1] with e' he'
    exact returnShape_eq_angle he'.1 he'.2 hv
  have hΘv : deriv (fun v' => returnShape e v') v = ∫ θ in (0 : ℝ)..Real.pi, angleRv e v θ := by
    rw [← (hasDerivAt_angle_v he he1 hv).deriv]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hv] with v' hv'
    exact returnShape_eq_angle he he1 hv'
  have hCv := closureShape_deriv_v_pos he he1 hv hcl
  have hsc := closureShape_scaling_neg he he1 hv hcl
  rw [hΘe, hΘv]
  set Ce := deriv (fun e' => closureShape e' v) e
  set Cv := deriv (fun v' => closureShape e v') v
  have hU := angleU_pos he he1
  have hUc := continuous_angleU he he1
  have hUec := continuous_angleUe he he1
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsU : ∀ θ, 0 < Real.sqrt (v + angleU e θ) := fun θ =>
    Real.sqrt_pos.mpr (by linarith [hU θ])
  have hden : ∀ θ, 0 < (v + angleU e θ) * Real.sqrt (v + angleU e θ) := fun θ =>
    mul_pos (by linarith [hU θ]) (hsU θ)
  have hsUc : Continuous fun θ => Real.sqrt (v + angleU e θ) := by fun_prop
  have hRe : Continuous (angleRe e v) := by
    unfold angleRe
    exact Continuous.div (continuous_const.mul hUec) ((continuous_const.add hUc).mul hsUc)
      fun θ => (hden θ).ne'
  have hRv : Continuous (angleRv e v) := by
    unfold angleRv
    exact Continuous.div hUc (continuous_const.mul ((continuous_const.add hUc).mul hsUc))
      fun θ => (mul_pos (mul_pos two_pos hsv) (hden θ)).ne'
  have hc1 : Continuous fun θ => Cv * angleRe e v θ := continuous_const.mul hRe
  have hc2 : Continuous fun θ => Ce * angleRv e v θ := continuous_const.mul hRv
  have hc3 : Continuous fun θ => Cv * angleRe e v θ - Ce * angleRv e v θ := hc1.sub hc2
  have hi1 := hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi
  have hi2 := hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi
  rw [mul_comm, mul_comm (∫ θ in (0 : ℝ)..Real.pi, angleRv e v θ),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi1 hi2]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc3.intervalIntegrable _ _)
    (fun θ _ => ?_) Real.pi_pos
  have hle := angleUe_le he he1 θ
  have hUθ := hU θ
  have hpt : Cv * angleRe e v θ - Ce * angleRv e v θ =
      (-(Cv * v * angleUe e θ) - Ce * angleU e θ) /
        (2 * Real.sqrt v * ((v + angleU e θ) * Real.sqrt (v + angleU e θ))) := by
    unfold angleRe angleRv
    have := hden θ
    have h2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
    field_simp
    linear_combination (-(Cv * angleUe e θ)) * h2
  rw [hpt]
  refine div_pos ?_ (mul_pos (mul_pos two_pos hsv) (hden θ))
  -- `-Ce > v Cv / e` and `Ue ≤ U/(1+e) < U/e`
  have hCe : v * Cv < -(e * Ce) := by linarith
  have h1 : Cv * v * angleUe e θ ≤ Cv * v * (angleU e θ / (1 + e)) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have h3 : Cv * v * (angleU e θ / (1 + e)) < Cv * v * angleU e θ / e := by
    rw [mul_div_assoc]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact div_lt_div_of_pos_left hUθ he (by linarith)
  have h4 : Cv * v * angleU e θ / e < -(Ce * angleU e θ) := by
    rw [div_lt_iff₀ he]
    nlinarith
  linarith

/-! ### The closure integral -/

theorem shape_zero_mem (h : UnitJoin K P A x₀ a b) (hpath : IsShapePath K P A K₁ P₁ A₁ x₀ a b m e v) :
    0 < e 0 ∧ e 0 < 1 ∧ 0 < v 0 ∧ 0 < m 0 := by
  have ha := h.a_pos
  have hab : a < b := h.a_lt.trans h.lt_b
  have hx := h.x₀_neg
  rw [hpath.e_zero, hpath.v_zero, hpath.m_zero]
  refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith),
    div_pos (by linarith) (by linarith), by linarith⟩

/-- The closure integral in shape coordinates: `closureIntegral = -(P √m / 4) · Ĉ(e, v)`. -/
theorem closureShape_zero (h : UnitJoin K P A x₀ a b)
    (hpath : IsShapePath K P A K₁ P₁ A₁ x₀ a b m e v) (hcl : closureIntegral K P x₀ a b = 0) :
    closureShape (e 0) (v 0) = 0 := by
  obtain ⟨he0, he1, hv0, hm0⟩ := shape_zero_mem h hpath
  obtain ⟨hK, hP, -⟩ := hpath.shape.self_of_nhds
  simp only [zero_mul, add_zero] at hK hP
  have hab : a < b := h.a_lt.trans h.lt_b
  have ha := h.a_pos
  have hab0 : a + b ≠ 0 := by linarith
  have hba0 : b + a ≠ 0 := by linarith
  have hm0e : m 0 = (a + b) / 2 := hpath.m_zero
  have he0e : e 0 = (b - a) / (b + a) := hpath.e_zero
  have hv0e : v 0 = -2 * x₀ / (a + b) := hpath.v_zero
  set m₀ := m 0
  set e₀ := e 0
  set v₀ := v 0
  set L := shapeL e₀ v₀
  have hKL : K = L * (1 - v₀ / 2) := by rw [← hK]; rfl
  have hPL : P = 2 * L / m₀ := by rw [← hP]; rfl
  have hsm : 0 < Real.sqrt m₀ := Real.sqrt_pos.mpr hm0
  have key : closureIntegral K P x₀ a b = (-(P * m₀) / (4 * Real.sqrt m₀)) * closureShape e₀ v₀ := by
    unfold closureIntegral closureShape
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hc1 := Real.neg_one_le_cos t
    have hpos : 0 < 1 + v₀ + e₀ * Real.cos t := by nlinarith
    have hsq : 0 < Real.sqrt (1 + v₀ + e₀ * Real.cos t) := Real.sqrt_pos.mpr hpos
    have hx : meridianX a b t - x₀ = m₀ * (1 + v₀ + e₀ * Real.cos t) := by
      unfold meridianX
      rw [hm0e, hv0e, he0e]
      field_simp
      ring
    have hxm : meridianX a b t = m₀ + m₀ * e₀ * Real.cos t := by
      unfold meridianX
      rw [hm0e, he0e]
      field_simp
      ring
    rw [hx, Real.sqrt_mul hm0.le, hxm, hKL, hPL]
    field_simp
    ring
  rw [key] at hcl
  rcases mul_eq_zero.mp hcl with h0 | h0
  · exfalso
    have : 0 < P * m₀ / (4 * Real.sqrt m₀) := by
      have := h.P_pos; positivity
    rw [neg_div] at h0
    linarith
  · exact h0

/-! ### Derivative of the closure function -/
/-- The shape map in polynomial form: `4K = P m (2 - v)`, `P² m² (v² + 4v + 4e²) = 16`,
`4A² = P² m³ v (1 - e²)`. -/
theorem shape_poly {m e v : ℝ} (hm : 0 < m) (hX : 0 < e ^ 2 + v + v ^ 2 / 4) :
    4 * shapeK e v = shapeP m e v * m * (2 - v) ∧
    shapeP m e v ^ 2 * m ^ 2 * (v ^ 2 + 4 * v + 4 * e ^ 2) = 16 ∧
    4 * shapeA2 m e v = shapeP m e v ^ 2 * m ^ 3 * v * (1 - e ^ 2) := by
  have hs := Real.sq_sqrt hX.le
  have hs0 := (Real.sqrt_pos.mpr hX).ne'
  unfold shapeK shapeP shapeA2 shapeL
  set s := Real.sqrt (e ^ 2 + v + v ^ 2 / 4)
  have h4 : v ^ 2 + 4 * v + 4 * e ^ 2 = 4 * s ^ 2 := by rw [hs]; ring
  refine ⟨by field_simp; ring, ?_, by field_simp; ring⟩
  rw [h4]
  field_simp
  ring

theorem hasDerivAt_sq' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s => f s ^ 2) (2 * f x * f') x :=
  ((hf.fun_mul hf).congr_of_eventuallyEq (Eventually.of_forall fun s => sq (f s))).congr_deriv
    (by ring)

theorem hasDerivAt_cube' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s => f s ^ 3) (3 * f x ^ 2 * f') x :=
  (((hasDerivAt_sq' hf).fun_mul hf).congr_of_eventuallyEq
    (Eventually.of_forall fun s => pow_succ (f s) 2)).congr_deriv (by ring)

/-- The linearized shape map and the unit profile equations give two linear relations on
`(m₁, e₁, v₁)` (coefficients by computer algebra, checked by `ring`). -/
theorem shape_lin {P m e v K A2 K₁ P₁ a₁ m₁ e₁ v₁ : ℝ}
    (hS1 : 4 * K = P * m * (2 - v)) (hS2 : P ^ 2 * m ^ 2 * (v ^ 2 + 4 * v + 4 * e ^ 2) = 16)
    (hS3 : 4 * A2 = P ^ 2 * m ^ 3 * v * (1 - e ^ 2))
    (hD1 : 4 * K₁ = (P₁ * m + P * m₁) * (2 - v) - P * m * v₁)
    (hD2 : 2 * P * P₁ * m ^ 2 * (v ^ 2 + 4 * v + 4 * e ^ 2) +
      2 * P ^ 2 * m * m₁ * (v ^ 2 + 4 * v + 4 * e ^ 2) +
      P ^ 2 * m ^ 2 * (2 * v * v₁ + 4 * v₁ + 8 * e * e₁) = 0)
    (hD3 : 4 * a₁ = 2 * P * P₁ * m ^ 3 * v * (1 - e ^ 2) + 3 * P ^ 2 * m ^ 2 * m₁ * v * (1 - e ^ 2) +
      P ^ 2 * m ^ 3 * v₁ * (1 - e ^ 2) - 2 * P ^ 2 * m ^ 3 * v * e * e₁)
    (r1 : P₁ = 3 / 2 * P ^ 2) (r2 : -4 * K * P + 2 * K₁ + P₁ * A2 - a₁ / 2 * P = 0)
    (r3 : 2 * K ^ 2 - 2 * A2 * K₁ - 2 + K * a₁ = 0)
    (hP : P ≠ 0) (hm : m ≠ 0) (he : e ≠ 0) (h1 : 1 + v - e ≠ 0) (h2 : 1 + v + e ≠ 0)
    (h3 : P ^ 2 * e ^ 2 * m ^ 2 * v - P ^ 2 * m ^ 2 * v - 2 * v + 4 ≠ 0) :
    m * v * e₁ + e * (2 + v) * m₁ = 0 ∧
      m * v₁ * (2 + v) + m₁ * v * (1 + v) - 2 * m * e * e₁ - 2 * e ^ 2 * m₁ = 0 := by
  subst r1
  obtain rfl : K = P * m * (2 - v) / 4 := by linarith
  obtain rfl : A2 = P ^ 2 * m ^ 3 * v * (1 - e ^ 2) / 4 := by linarith
  obtain rfl : K₁ = ((3 / 2 * P ^ 2 * m + P * m₁) * (2 - v) - P * m * v₁) / 4 := by linarith
  obtain rfl : a₁ = (2 * P * (3 / 2 * P ^ 2) * m ^ 3 * v * (1 - e ^ 2) +
      3 * P ^ 2 * m ^ 2 * m₁ * v * (1 - e ^ 2) + P ^ 2 * m ^ 3 * v₁ * (1 - e ^ 2) -
      2 * P ^ 2 * m ^ 3 * v * e * e₁) / 4 := by linarith
  have hdet : -P^6*e*m^6*(-e + v + 1)*(e + v + 1)*(P^2*e^2*m^2*v - P^2*m^2*v - 2*v + 4)/4 ≠ 0 := by
    have h1' : -e + v + 1 ≠ 0 := by intro h; exact h1 (by linarith)
    have h2' : e + v + 1 ≠ 0 := by intro h; exact h2 (by linarith)
    have := pow_ne_zero 6 hP
    have := pow_ne_zero 6 hm
    simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero,
      or_false, not_or]
    tauto
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_left hdet
    linear_combination (-P^4*m^5*v*(e^2 + v + 1)*(P^2*e^2*m^2*v - P^2*m^2*v - 2*v + 4)/32) * hD2 + (P^5*m^6*(-2*e + v)*(2*e + v)*(v + 2)*(-e^2 + v + 1)/4) * r2 + (-P^3*m^3*(-4*P^2*e^4*m^2 + 3*P^2*e^2*m^2*v^2 + 4*P^2*e^2*m^2*v + 4*P^2*e^2*m^2 + P^2*m^2*v^3 + P^2*m^2*v^2 + 16*e^2 - 8*v^2 - 8*v)/2) * r3 - (-P^3*m^3*(3*P^4*e^4*m^4*v^2 + 3*P^4*e^2*m^4*v^3 - 3*P^4*m^4*v^3 - 3*P^4*m^4*v^2 + 2*P^2*e^2*m^2*v^2 + 20*P^2*e^2*m^2*v - 6*P^2*m^2*v^3 - 2*P^2*m^2*v^2 + 4*P^2*m^2*v + 32*e^2 - 16*v^2 - 16*v)/32) * hS2
  · refine (mul_eq_zero.mp ?_).resolve_left hdet
    linear_combination (-P^4*e*m^5*(2*e^2 + v^2 + 2*v - 2)*(P^2*e^2*m^2*v - P^2*m^2*v - 2*v + 4)/32) * hD2 + (-3*P^5*e*m^6*v*(-2*e + v)*(2*e + v)*(v + 2)/4) * r2 + (3*P^3*e*m^3*(v + 2)*(P^2*m^2*v^2 + 2*P^2*m^2*v - 8)/2) * r3 - (-3*P^3*e*m^3*(2*P^4*e^4*m^4*v + P^4*e^2*m^4*v^3 + 2*P^4*e^2*m^4*v^2 - 4*P^4*e^2*m^4*v - P^4*m^4*v^3 - 2*P^4*m^4*v^2 + 2*P^4*m^4*v + 4*P^2*e^2*m^2*v + 8*P^2*e^2*m^2 - 2*P^2*m^2*v^3 + 4*P^2*m^2*v - 8*P^2*m^2 + 16*v + 32)/32) * hS2


/-- The linearization of the shape map along a shape path, in polynomial form. -/
theorem shapePath_lin (h : UnitJoin K P A x₀ a b) (hpath : IsShapePath K P A K₁ P₁ A₁ x₀ a b m e v) :
    4 * K = P * m 0 * (2 - v 0) ∧ P ^ 2 * m 0 ^ 2 * (v 0 ^ 2 + 4 * v 0 + 4 * e 0 ^ 2) = 16 ∧
    4 * A ^ 2 = P ^ 2 * m 0 ^ 3 * v 0 * (1 - e 0 ^ 2) ∧
    4 * K₁ = (P₁ * m 0 + P * deriv m 0) * (2 - v 0) - P * m 0 * deriv v 0 ∧
    2 * P * P₁ * m 0 ^ 2 * (v 0 ^ 2 + 4 * v 0 + 4 * e 0 ^ 2) +
      2 * P ^ 2 * m 0 * deriv m 0 * (v 0 ^ 2 + 4 * v 0 + 4 * e 0 ^ 2) +
      P ^ 2 * m 0 ^ 2 * (2 * v 0 * deriv v 0 + 4 * deriv v 0 + 8 * e 0 * deriv e 0) = 0 ∧
    4 * (2 * A * A₁) = 2 * P * P₁ * m 0 ^ 3 * v 0 * (1 - e 0 ^ 2) +
      3 * P ^ 2 * m 0 ^ 2 * deriv m 0 * v 0 * (1 - e 0 ^ 2) +
      P ^ 2 * m 0 ^ 3 * deriv v 0 * (1 - e 0 ^ 2) -
      2 * P ^ 2 * m 0 ^ 3 * v 0 * e 0 * deriv e 0 := by
  obtain ⟨he0, -, hv0, hm0⟩ := shape_zero_mem h hpath
  have hmd := (hpath.m_smooth.differentiableAt one_ne_zero).hasDerivAt
  have hed := (hpath.e_smooth.differentiableAt one_ne_zero).hasDerivAt
  have hvd := (hpath.v_smooth.differentiableAt one_ne_zero).hasDerivAt
  have hmpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < m s :=
    continuousAt_const.eventually_lt hpath.m_smooth.continuousAt hm0
  have hXc : ContinuousAt (fun s => e s ^ 2 + v s + v s ^ 2 / 4) 0 :=
    ((hed.continuousAt.pow 2).add hvd.continuousAt).add ((hvd.continuousAt.pow 2).div_const 4)
  have hXpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < e s ^ 2 + v s + v s ^ 2 / 4 :=
    continuousAt_const.eventually_lt hXc (by positivity)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 4 * (K + s * K₁) = (P + s * P₁) * m s * (2 - v s) ∧
      (P + s * P₁) ^ 2 * m s ^ 2 * (v s ^ 2 + 4 * v s + 4 * e s ^ 2) = 16 ∧
      4 * (A ^ 2 + s * (2 * A * A₁)) = (P + s * P₁) ^ 2 * m s ^ 3 * v s * (1 - e s ^ 2) := by
    filter_upwards [hpath.shape, hmpos, hXpos] with s hs hm hX
    obtain ⟨hs1, hs2, hs3⟩ := hs
    rw [← hs1, ← hs2, ← hs3]
    exact shape_poly hm hX
  obtain ⟨h1, h2, h3⟩ := hev.self_of_nhds
  simp only [zero_mul, add_zero] at h1 h2 h3
  have hPl : HasDerivAt (fun s : ℝ => P + s * P₁) P₁ 0 := (hasDerivAt_mul_const P₁).const_add P
  have d1 : HasDerivAt (fun s : ℝ => 4 * (K + s * K₁)) (4 * K₁) 0 :=
    ((hasDerivAt_mul_const K₁).const_add K).const_mul 4
  have g1 : HasDerivAt (fun s => (P + s * P₁) * m s * (2 - v s))
      ((P₁ * m 0 + P * deriv m 0) * (2 - v 0) - P * m 0 * deriv v 0) 0 :=
    ((hPl.fun_mul hmd).fun_mul (hvd.const_sub 2)).congr_deriv (by ring)
  have g2 : HasDerivAt (fun s => (P + s * P₁) ^ 2 * m s ^ 2 * (v s ^ 2 + 4 * v s + 4 * e s ^ 2))
      (2 * P * P₁ * m 0 ^ 2 * (v 0 ^ 2 + 4 * v 0 + 4 * e 0 ^ 2) +
        2 * P ^ 2 * m 0 * deriv m 0 * (v 0 ^ 2 + 4 * v 0 + 4 * e 0 ^ 2) +
        P ^ 2 * m 0 ^ 2 * (2 * v 0 * deriv v 0 + 4 * deriv v 0 + 8 * e 0 * deriv e 0)) 0 :=
    (((hasDerivAt_sq' hPl).fun_mul (hasDerivAt_sq' hmd)).fun_mul
      (((hasDerivAt_sq' hvd).fun_add (hvd.const_mul 4)).fun_add
        ((hasDerivAt_sq' hed).const_mul 4))).congr_deriv
      (by ring)
  have d3 : HasDerivAt (fun s : ℝ => 4 * (A ^ 2 + s * (2 * A * A₁))) (4 * (2 * A * A₁)) 0 :=
    ((hasDerivAt_mul_const (2 * A * A₁)).const_add (A ^ 2)).const_mul 4
  have g3 : HasDerivAt (fun s => (P + s * P₁) ^ 2 * m s ^ 3 * v s * (1 - e s ^ 2))
      (2 * P * P₁ * m 0 ^ 3 * v 0 * (1 - e 0 ^ 2) +
        3 * P ^ 2 * m 0 ^ 2 * deriv m 0 * v 0 * (1 - e 0 ^ 2) +
        P ^ 2 * m 0 ^ 3 * deriv v 0 * (1 - e 0 ^ 2) -
        2 * P ^ 2 * m 0 ^ 3 * v 0 * e 0 * deriv e 0) 0 :=
    ((((hasDerivAt_sq' hPl).fun_mul (hasDerivAt_cube' hmd)).fun_mul hvd).fun_mul
      ((hasDerivAt_sq' hed).const_sub 1)).congr_deriv (by ring)
  refine ⟨h1, h2, h3, d1.unique (g1.congr_of_eventuallyEq (hev.mono fun s hs => hs.1)),
    ((hasDerivAt_const (0 : ℝ) (16 : ℝ)).unique
      (g2.congr_of_eventuallyEq (hev.mono fun s hs => hs.2.1.symm))).symm,
    d3.unique (g3.congr_of_eventuallyEq (hev.mono fun s hs => hs.2.2))⟩

/-- The two linear relations on `(m₁, e₁, v₁)` from the shape map and the unit profile equations. -/
theorem shapePath_relations (h : UnitJoin K P A x₀ a b) (hrows : ProfileRows 1 0 K P A K₁ P₁ A₁)
    (hpath : IsShapePath K P A K₁ P₁ A₁ x₀ a b m e v) :
    m 0 * v 0 * deriv e 0 + e 0 * (2 + v 0) * deriv m 0 = 0 ∧
      m 0 * deriv v 0 * (2 + v 0) + deriv m 0 * v 0 * (1 + v 0) - 2 * m 0 * e 0 * deriv e 0 -
        2 * e 0 ^ 2 * deriv m 0 = 0 := by
  obtain ⟨he0, he0', hv0, hm0⟩ := shape_zero_mem h hpath
  obtain ⟨hS1, hS2, hS3, hD1, hD2, hD3⟩ := shapePath_lin h hpath
  obtain ⟨r1, r2, r3⟩ := hrows
  have hP := h.P_pos
  have hgap : A ^ 2 * P < 2 * K := by
    have h1 := h.gap
    have h2 := h.a_lt
    have : a * P < 2 * K := by rwa [lt_div_iff₀ hP] at h2
    nlinarith
  have h3 : P ^ 2 * e 0 ^ 2 * m 0 ^ 2 * v 0 - P ^ 2 * m 0 ^ 2 * v 0 - 2 * v 0 + 4 ≠ 0 := by
    intro h0
    have : P * m 0 * (P ^ 2 * e 0 ^ 2 * m 0 ^ 2 * v 0 - P ^ 2 * m 0 ^ 2 * v 0 - 2 * v 0 + 4) =
        4 * (2 * K - A ^ 2 * P) := by linear_combination -2 * hS1 + P * hS3
    rw [h0, mul_zero] at this
    linarith
  exact shape_lin (A2 := A ^ 2) (a₁ := 2 * A * A₁) hS1 hS2 hS3 hD1 hD2 hD3 (by linarith)
    (by linear_combination r2) (by linear_combination r3) hP.ne' hm0.ne' he0.ne' (by linarith)
    (by linarith) h3

/-- The boundary term for the closure function. -/
noncomputable def closureBoundary (e v r t : ℝ) : ℝ :=
  r * Real.sin t / Real.sqrt (1 + v + e * Real.cos t)

/-- The `t`-derivative of `closureBoundary`. -/
noncomputable def closureBoundaryD (e v r t : ℝ) : ℝ :=
  r * (Real.cos t / Real.sqrt (1 + v + e * Real.cos t) +
    e * Real.sin t ^ 2 / (2 * (1 + v + e * Real.cos t) * Real.sqrt (1 + v + e * Real.cos t)))

theorem hasDerivAt_closureBoundary {e v r t : ℝ} (hq : 0 < 1 + v + e * Real.cos t) :
    HasDerivAt (closureBoundary e v r) (closureBoundaryD e v r t) t := by
  have hs0 := (Real.sqrt_pos.mpr hq).ne'
  have hs := Real.sq_sqrt hq.le
  have h1 : HasDerivAt (fun t => 1 + v + e * Real.cos t) (e * -Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_mul e).const_add (1 + v)
  have h2 := ((Real.hasDerivAt_sin t).const_mul r).div (h1.sqrt hq.ne') hs0
  refine h2.congr_deriv ?_
  unfold closureBoundaryD
  set s := Real.sqrt (1 + v + e * Real.cos t)
  rw [← hs]
  field_simp
  ring

theorem continuous_closureBoundaryD {e v r : ℝ} (hq : ∀ t, 0 < 1 + v + e * Real.cos t) :
    Continuous (closureBoundaryD e v r) := by
  have c1 : Continuous fun t => Real.cos t / Real.sqrt (1 + v + e * Real.cos t) :=
    Continuous.div (by fun_prop) (by fun_prop) fun t => (Real.sqrt_pos.mpr (hq t)).ne'
  have c2 : Continuous fun t => e * Real.sin t ^ 2 /
      (2 * (1 + v + e * Real.cos t) * Real.sqrt (1 + v + e * Real.cos t)) :=
    by
      have hn : Continuous fun t => e * Real.sin t ^ 2 := by fun_prop
      have hdc : Continuous fun t =>
          2 * (1 + v + e * Real.cos t) * Real.sqrt (1 + v + e * Real.cos t) := by fun_prop
      exact hn.div hdc
        fun t => (mul_pos (mul_pos two_pos (hq t)) (Real.sqrt_pos.mpr (hq t))).ne'
  exact continuous_const.fun_mul (c1.fun_add c2)

/-- The pointwise identity for `Ĉ`, with the explicit boundary term. -/
theorem closure_pointwise {e v e₁ v₁ μ : ℝ} (hq : ∀ t, 0 < 1 + v + e * Real.cos t)
    (R1 : v * e₁ + e * (2 + v) * μ = 0)
    (R0 : v₁ * (2 + v) + μ * v * (1 + v) - 2 * e * e₁ - 2 * e ^ 2 * μ = 0) (t : ℝ) :
    closureShapeDe e v t * e₁ + closureShapeDv e v t * v₁ =
      closureBoundaryD e v (2 * e₁ + 2 * e * μ) t -
        μ / 2 * ((v + 2 * e * Real.cos t) / Real.sqrt (1 + v + e * Real.cos t)) := by
  have hq' := hq t
  have hs0 := (Real.sqrt_pos.mpr hq').ne'
  have hs := Real.sq_sqrt hq'.le
  have hsc := Real.sin_sq_add_cos_sq t
  unfold closureShapeDe closureShapeDv closureBoundaryD
  set s := Real.sqrt (1 + v + e * Real.cos t)
  set c := Real.cos t
  set r := 2 * e₁ + 2 * e * μ
  have key : e₁ * (4 * c * s ^ 2 - (v + 2 * e * c) * c) + v₁ * (2 * s ^ 2 - v - 2 * e * c) +
      μ * s ^ 2 * (v + 2 * e * c) - r * (2 * c * s ^ 2 + e * Real.sin t ^ 2) = 0 := by
    linear_combination R0 - c * R1 - r * e * hsc +
      (4 * c * e₁ + μ * (v + 2 * e * c) - 2 * r * c + 2 * v₁) * hs
  rw [← hs]
  have hfin : (2 * c / s - (v + 2 * e * c) * c / (2 * s ^ 2 * s)) * e₁ +
      (1 / s - (v + 2 * e * c) / (2 * s ^ 2 * s)) * v₁ -
      (r * (c / s + e * Real.sin t ^ 2 / (2 * s ^ 2 * s)) - μ / 2 * ((v + 2 * e * c) / s)) =
      (e₁ * (4 * c * s ^ 2 - (v + 2 * e * c) * c) + v₁ * (2 * s ^ 2 - v - 2 * e * c) +
        μ * s ^ 2 * (v + 2 * e * c) - r * (2 * c * s ^ 2 + e * Real.sin t ^ 2)) / (2 * s ^ 3) := by
    field_simp
    ring
  linear_combination hfin + key / (2 * s ^ 3)

/-- **Stationarity in shape coordinates.** Under the unit profile equations, the
closure function is stationary along the shape path:
`DĈ(e₀, v₀)(e₁, v₁) = -(m₁/2m) Ĉ(e₀, v₀) = 0`. Proof: pointwise,
`∂_e(integrand) e₁ + ∂_v(integrand) v₁ + (m₁/2m)(integrand) = Q'(t)` with the explicit
boundary term `Q = r sin t / √(1 + v + e cos t)` (`closure_pointwise`, from the two relations
of `shapePath_relations`); `Q` vanishes at `0` and `π`. -/
theorem lemmaT_closure (h : UnitJoin K P A x₀ a b) (hrows : ProfileRows 1 0 K P A K₁ P₁ A₁)
    (hpath : IsShapePath K P A K₁ P₁ A₁ x₀ a b m e v) (hcl : closureShape (e 0) (v 0) = 0) :
    deriv (fun e' => closureShape e' (v 0)) (e 0) * deriv e 0 +
      deriv (fun v' => closureShape (e 0) v') (v 0) * deriv v 0 = 0 := by
  obtain ⟨he0, he0', hv0, hm0⟩ := shape_zero_mem h hpath
  obtain ⟨hR1, hR0⟩ := shapePath_relations h hrows hpath
  set μ := deriv m 0 / m 0 with hμ
  have hmμ : m 0 * μ = deriv m 0 := mul_div_cancel₀ _ hm0.ne'
  have R1 : v 0 * deriv e 0 + e 0 * (2 + v 0) * μ = 0 := by
    have : m 0 * (v 0 * deriv e 0 + e 0 * (2 + v 0) * μ) = 0 := by
      linear_combination hR1 + e 0 * (2 + v 0) * hmμ
    exact (mul_eq_zero.mp this).resolve_left hm0.ne'
  have R0 : deriv v 0 * (2 + v 0) + μ * v 0 * (1 + v 0) - 2 * e 0 * deriv e 0 -
      2 * e 0 ^ 2 * μ = 0 := by
    have : m 0 * (deriv v 0 * (2 + v 0) + μ * v 0 * (1 + v 0) - 2 * e 0 * deriv e 0 -
        2 * e 0 ^ 2 * μ) = 0 := by
      linear_combination hR0 + (v 0 * (1 + v 0) - 2 * e 0 ^ 2) * hmμ
    exact (mul_eq_zero.mp this).resolve_left hm0.ne'
  have hq : ∀ t, 0 < 1 + v 0 + e 0 * Real.cos t := fun t => (shape_q_pos he0 he0' t).trans' hv0
  rw [(hasDerivAt_closureShape_e he0 he0' hv0).deriv, (hasDerivAt_closureShape_v he0 he0' hv0).deriv]
  have hint : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 Real.pi :=
    fun hf => hf.intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun t => closureShapeDe (e 0) (v 0) t * deriv e 0) volume 0
      Real.pi := hint ((continuous_closureShapeDe hq).fun_mul continuous_const)
  have i2 : IntervalIntegrable (fun t => closureShapeDv (e 0) (v 0) t * deriv v 0) volume 0
      Real.pi := hint ((continuous_closureShapeDv hq).fun_mul continuous_const)
  have i3 : IntervalIntegrable (fun t => closureBoundaryD (e 0) (v 0)
      (2 * deriv e 0 + 2 * e 0 * μ) t) volume 0 Real.pi := hint (continuous_closureBoundaryD hq)
  have i4 : IntervalIntegrable (fun t => μ / 2 * ((v 0 + 2 * e 0 * Real.cos t) /
      Real.sqrt (1 + v 0 + e 0 * Real.cos t))) volume 0 Real.pi :=
    hint (continuous_const.fun_mul (continuous_closureShape_integrand hq))
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_congr (fun t _ => closure_pointwise hq R1 R0 t),
    intervalIntegral.integral_sub i3 i4, intervalIntegral.integral_const_mul]
  have hcl' : ∫ t in (0 : ℝ)..Real.pi,
      (v 0 + 2 * e 0 * Real.cos t) / Real.sqrt (1 + v 0 + e 0 * Real.cos t) = 0 := hcl
  rw [hcl', mul_zero, sub_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_closureBoundary (hq t)) (hint (continuous_closureBoundaryD hq))]
  simp [closureBoundary]

/-- The shape parameter `e` moves along the line of first jets: `e₁ ≠ 0`. -/
theorem deriv_e_ne_zero (h : UnitJoin K P A x₀ a b) (hrows : ProfileRows 1 0 K P A K₁ P₁ A₁)
    (hpath : IsShapePath K P A K₁ P₁ A₁ x₀ a b m e v) (hcl : closureShape (e 0) (v 0) = 0) :
    deriv e 0 ≠ 0 := by
  intro he1
  obtain ⟨he0, he0', hv0, hm0⟩ := shape_zero_mem h hpath
  have hT2 := lemmaT_closure h hrows hpath hcl
  have hD1 := closureShape_deriv_v_pos he0 he0' hv0 hcl
  have hv1 : deriv v 0 = 0 := by
    rw [he1, mul_zero, zero_add] at hT2
    exact (mul_eq_zero.mp hT2).resolve_left hD1.ne'
  have hed : HasDerivAt e 0 0 := by
    have := (hpath.e_smooth.differentiableAt one_ne_zero).hasDerivAt
    rwa [he1] at this
  have hvd : HasDerivAt v 0 0 := by
    have := (hpath.v_smooth.differentiableAt one_ne_zero).hasDerivAt
    rwa [hv1] at this
  have hg0 : 0 < e 0 ^ 2 + v 0 + v 0 ^ 2 / 4 := by positivity
  have hg : HasDerivAt (fun s => e s ^ 2 + v s + v s ^ 2 / 4) 0 0 := by
    exact (((hed.pow 2).add hvd).add ((hvd.pow 2).div_const 4)).congr_deriv (by simp)
  have hL : HasDerivAt (fun s => shapeL (e s) (v s)) 0 0 := by
    exact ((hg.sqrt hg0.ne').inv (Real.sqrt_pos.mpr hg0).ne').congr_deriv (by simp)
  -- `K₁ = 0`
  have hKd : HasDerivAt (fun s => shapeK (e s) (v s)) 0 0 := by
    exact (hL.mul ((hvd.div_const 2).const_sub 1)).congr_deriv (by simp)
  have hKd' : HasDerivAt (fun s => shapeK (e s) (v s)) K₁ 0 := by
    have hlin : HasDerivAt (fun s : ℝ => K + s * K₁) K₁ 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).mul_const K₁).const_add K).congr_deriv (by simp)
    exact hlin.congr_of_eventuallyEq (hpath.shape.mono fun s hs => hs.1)
  have hK1 : K₁ = 0 := hKd'.unique hKd
  -- `a₁ P + a P₁ = 0`, since `a P = 2 L³ v (1 - e²)` depends on `(e, v)` only
  have hmpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < m s :=
    continuousAt_const.eventually_lt hpath.m_smooth.continuousAt hm0
  have haPd : HasDerivAt (fun s => shapeA2 (m s) (e s) (v s) * shapeP (m s) (e s) (v s)) 0 0 := by
    have h3 : HasDerivAt (fun s => 2 * shapeL (e s) (v s) ^ 3 * v s * (1 - e s ^ 2)) 0 0 := by
      exact ((((hL.pow 3).const_mul 2).mul hvd).mul ((hed.pow 2).const_sub 1)).congr_deriv
        (by simp)
    refine h3.congr_of_eventuallyEq (hmpos.mono fun s hs => ?_)
    unfold shapeA2 shapeP
    field_simp
  have haPd' : HasDerivAt (fun s => shapeA2 (m s) (e s) (v s) * shapeP (m s) (e s) (v s))
      (2 * A * A₁ * P + A ^ 2 * P₁) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => (A ^ 2 + s * (2 * A * A₁)) * (P + s * P₁))
        (2 * A * A₁ * P + A ^ 2 * P₁) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => A ^ 2 + s * (2 * A * A₁)) (2 * A * A₁) 0 := by
        exact (((hasDerivAt_id (0 : ℝ)).mul_const (2 * A * A₁)).const_add (A ^ 2)).congr_deriv
          (by simp)
      have h2 : HasDerivAt (fun s : ℝ => P + s * P₁) P₁ 0 := by
        exact (((hasDerivAt_id (0 : ℝ)).mul_const P₁).const_add P).congr_deriv (by simp)
      exact (h1.mul h2).congr_deriv (by simp)
    exact hlin.congr_of_eventuallyEq (hpath.shape.mono fun s hs => by simp only [hs.2.1, hs.2.2])
  have haP : 2 * A * A₁ * P + A ^ 2 * P₁ = 0 := haPd'.unique haPd
  -- The unit profile rows are then inconsistent
  obtain ⟨h2, h1, h0⟩ := hrows
  have hP := h.P_pos
  subst hK1
  have hP1 : P₁ = 3 / 2 * P ^ 2 := by linarith
  have hy : A * A₁ = -(3 / 4) * A ^ 2 * P := by
    have : P * (2 * (A * A₁) + 3 / 2 * A ^ 2 * P) = 0 := by
      rw [hP1] at haP; linear_combination haP
    have := (mul_eq_zero.mp this).resolve_left hP.ne'
    linarith
  have hK : K = 9 / 16 * P * A ^ 2 := by
    have : P * (-4 * K + 9 / 4 * P * A ^ 2) = 0 := by
      rw [hP1] at h1; linear_combination h1 + P * hy
    have := (mul_eq_zero.mp this).resolve_left hP.ne'
    linarith
  have : -(2 / 3) * K ^ 2 - 2 = 0 := by
    linear_combination h0 - 2 * K * hy - (8 / 3) * K * hK
  nlinarith [sq_nonneg K]

/-! ### Derivative of the return angle -/

/-- The third relation from the unit profile equations determines `e₁` itself,
`P m² (v² - 4e²) e₁ = 8 e (v + 2)`. -/
theorem shape_lin_e {P m e v K A2 K₁ P₁ a₁ m₁ e₁ v₁ : ℝ}
    (hS1 : 4 * K = P * m * (2 - v)) (hS2 : P ^ 2 * m ^ 2 * (v ^ 2 + 4 * v + 4 * e ^ 2) = 16)
    (hS3 : 4 * A2 = P ^ 2 * m ^ 3 * v * (1 - e ^ 2))
    (hD1 : 4 * K₁ = (P₁ * m + P * m₁) * (2 - v) - P * m * v₁)
    (hD2 : 2 * P * P₁ * m ^ 2 * (v ^ 2 + 4 * v + 4 * e ^ 2) +
      2 * P ^ 2 * m * m₁ * (v ^ 2 + 4 * v + 4 * e ^ 2) +
      P ^ 2 * m ^ 2 * (2 * v * v₁ + 4 * v₁ + 8 * e * e₁) = 0)
    (hD3 : 4 * a₁ = 2 * P * P₁ * m ^ 3 * v * (1 - e ^ 2) + 3 * P ^ 2 * m ^ 2 * m₁ * v * (1 - e ^ 2) +
      P ^ 2 * m ^ 3 * v₁ * (1 - e ^ 2) - 2 * P ^ 2 * m ^ 3 * v * e * e₁)
    (r1 : P₁ = 3 / 2 * P ^ 2) (r2 : -4 * K * P + 2 * K₁ + P₁ * A2 - a₁ / 2 * P = 0)
    (r3 : 2 * K ^ 2 - 2 * A2 * K₁ - 2 + K * a₁ = 0)
    (hP : P ≠ 0) (hm : m ≠ 0) (he : e ≠ 0) (h1 : 1 + v - e ≠ 0) (h2 : 1 + v + e ≠ 0)
    (h3 : P ^ 2 * e ^ 2 * m ^ 2 * v - P ^ 2 * m ^ 2 * v - 2 * v + 4 ≠ 0) :
    P * m ^ 2 * (v ^ 2 - 4 * e ^ 2) * e₁ = 8 * e * (v + 2) := by
  subst r1
  obtain rfl : K = P * m * (2 - v) / 4 := by linarith
  obtain rfl : A2 = P ^ 2 * m ^ 3 * v * (1 - e ^ 2) / 4 := by linarith
  obtain rfl : K₁ = ((3 / 2 * P ^ 2 * m + P * m₁) * (2 - v) - P * m * v₁) / 4 := by linarith
  obtain rfl : a₁ = (2 * P * (3 / 2 * P ^ 2) * m ^ 3 * v * (1 - e ^ 2) +
      3 * P ^ 2 * m ^ 2 * m₁ * v * (1 - e ^ 2) + P ^ 2 * m ^ 3 * v₁ * (1 - e ^ 2) -
      2 * P ^ 2 * m ^ 3 * v * e * e₁) / 4 := by linarith
  have hdet : -P^6*e*m^6*(-e + v + 1)*(e + v + 1)*(P^2*e^2*m^2*v - P^2*m^2*v - 2*v + 4)/4 ≠ 0 := by
    have h1' : -e + v + 1 ≠ 0 := by intro h; exact h1 (by linarith)
    have h2' : e + v + 1 ≠ 0 := by intro h; exact h2 (by linarith)
    have := pow_ne_zero 6 hP
    have := pow_ne_zero 6 hm
    simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero,
      or_false, not_or]
    tauto
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp ?_).resolve_left hdet
  linear_combination (P^5*m^6*(-2*e + v)*(e - 1)*(e + 1)*(2*e + v)*(v + 1)*(P^2*e^2*m^2*v - P^2*m^2*v - 2*v + 4)/32) * hD2 + (-P^6*m^7*(-2*e + v)*(e - 1)*(e + 1)*(2*e + v)*(v + 2)*(2*e^2 + v^2 + v)/4) * r2 + (P^4*m^4*(-2*e + v)*(2*e + v)*(-2*P^2*e^4*m^2 + P^2*e^2*m^2*v^2 + P^2*e^2*m^2*v + 2*P^2*e^2*m^2 - P^2*m^2*v^2 - P^2*m^2*v + 8*e^2 + 8*v + 8)/2) * r3 - (P^4*m^4*(-12*P^4*e^6*m^4*v^2 - 12*P^4*e^6*m^4*v + 3*P^4*e^4*m^4*v^4 + 3*P^4*e^4*m^4*v^3 + 24*P^4*e^4*m^4*v^2 + 24*P^4*e^4*m^4*v - 6*P^4*e^2*m^4*v^4 - 6*P^4*e^2*m^4*v^3 - 12*P^4*e^2*m^4*v^2 - 12*P^4*e^2*m^4*v + 3*P^4*m^4*v^4 + 3*P^4*m^4*v^3 - 56*P^2*e^4*m^2*v - 48*P^2*e^4*m^2 - 6*P^2*e^2*m^2*v^4 - 2*P^2*e^2*m^2*v^3 + 4*P^2*e^2*m^2*v^2 + 56*P^2*e^2*m^2*v + 48*P^2*e^2*m^2 + 6*P^2*m^2*v^4 + 2*P^2*m^2*v^3 - 4*P^2*m^2*v^2 - 64*e^4 + 16*e^2*v^2 - 64*e^2*v - 64*e^2 + 16*v^3 + 16*v^2)/32) * hS2

/-- Initial values of the shape path used in the shear calculation at unit strength. -/
theorem shapePath_data (h : UnitJoin K P A x₀ a b) (hrows : ProfileRows 1 0 K P A K₁ P₁ A₁)
    (hpath : IsShapePath K P A K₁ P₁ A₁ x₀ a b m e v) :
    P₁ = 3 / 2 * P ^ 2 ∧ P * m 0 ^ 2 * (v 0 ^ 2 - 4 * e 0 ^ 2) * deriv e 0 = 8 * e 0 * (v 0 + 2) ∧
      v 0 < 2 * e 0 ∧ A ^ 2 < m 0 * (1 - e 0) ∧ x₀ = -(m 0 * v 0) := by
  obtain ⟨he0, he0', hv0, hm0⟩ := shape_zero_mem h hpath
  obtain ⟨hS1, hS2, hS3, hD1, hD2, hD3⟩ := shapePath_lin h hpath
  obtain ⟨r1, r2, r3⟩ := hrows
  have hP := h.P_pos
  have hab : a < b := h.a_lt.trans h.lt_b
  have ha := h.a_pos
  have hgap : A ^ 2 * P < 2 * K := by
    have h1 := h.gap
    have h2 := h.a_lt
    have : a * P < 2 * K := by rwa [lt_div_iff₀ hP] at h2
    nlinarith
  have hF : P * m 0 * (P ^ 2 * e 0 ^ 2 * m 0 ^ 2 * v 0 - P ^ 2 * m 0 ^ 2 * v 0 - 2 * v 0 + 4) =
      4 * (2 * K - A ^ 2 * P) := by linear_combination -2 * hS1 + P * hS3
  have hFpos : 0 < P ^ 2 * e 0 ^ 2 * m 0 ^ 2 * v 0 - P ^ 2 * m 0 ^ 2 * v 0 - 2 * v 0 + 4 := by
    have : 0 < P * m 0 * (P ^ 2 * e 0 ^ 2 * m 0 ^ 2 * v 0 - P ^ 2 * m 0 ^ 2 * v 0 - 2 * v 0 + 4) := by
      rw [hF]; linarith
    exact pos_of_mul_pos_right this (by positivity)
  have h3 : P ^ 2 * e 0 ^ 2 * m 0 ^ 2 * v 0 - P ^ 2 * m 0 ^ 2 * v 0 - 2 * v 0 + 4 ≠ 0 := hFpos.ne'
  have hP1 : P₁ = 3 / 2 * P ^ 2 := by linarith
  have hab0 : a + b ≠ 0 := by linarith
  have hba0 : b + a ≠ 0 := by linarith
  have hma : m 0 * (1 - e 0) = a := by
    rw [hpath.m_zero, hpath.e_zero]
    field_simp
    ring
  have hx : x₀ = -(m 0 * v 0) := by
    rw [hpath.m_zero, hpath.v_zero]
    field_simp
  refine ⟨hP1, shape_lin_e (A2 := A ^ 2) (a₁ := 2 * A * A₁) hS1 hS2 hS3 hD1 hD2 hD3 hP1
    (by linear_combination r2) (by linear_combination r3) hP.ne' hm0.ne' he0.ne' (by linarith)
    (by linarith) h3, ?_, by rw [hma]; exact h.gap, hx⟩
  have hX : (P ^ 2 * e 0 ^ 2 * m 0 ^ 2 * v 0 - P ^ 2 * m 0 ^ 2 * v 0 - 2 * v 0 + 4) *
      (v 0 ^ 2 + 4 * v 0 + 4 * e 0 ^ 2) = (4 * e 0 ^ 2 - v 0 ^ 2) * (4 + 2 * v 0) := by
    linear_combination (-(v 0) * (1 - e 0 ^ 2)) * hS2
  have : 0 < (4 * e 0 ^ 2 - v 0 ^ 2) * (4 + 2 * v 0) := by rw [← hX]; positivity
  have : 0 < 4 * e 0 ^ 2 - v 0 ^ 2 := pos_of_mul_pos_left this (by linarith)
  nlinarith

/-- The half-angle substitution for a general integrand in `cos t`. -/
theorem integral_halfAngle {e : ℝ} (he : 0 < e) (he1 : e < 1) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc (-1) 1)) :
    ∫ t in (0 : ℝ)..Real.pi, G (Real.cos t) =
      ∫ θ in (0 : ℝ)..Real.pi, G ((Real.cos θ - e) / (1 - e * Real.cos θ)) *
        (Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos θ)) := by
  have hd : ∀ θ, 0 < 1 - e * Real.cos θ := fun θ => by
    have hc := Real.cos_le_one θ; have hc' := Real.neg_one_le_cos θ; nlinarith
  have hy1 : ∀ θ, -1 ≤ (Real.cos θ - e) / (1 - e * Real.cos θ) ∧
      (Real.cos θ - e) / (1 - e * Real.cos θ) ≤ 1 := fun θ => by
    have hc := Real.cos_le_one θ; have hc' := Real.neg_one_le_cos θ
    constructor
    · rw [le_div_iff₀ (hd θ)]; nlinarith
    · rw [div_le_iff₀ (hd θ)]; nlinarith
  have hyc : Continuous fun θ => (Real.cos θ - e) / (1 - e * Real.cos θ) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ => (hd θ).ne'
  have hfc : Continuous fun θ => Real.arccos ((Real.cos θ - e) / (1 - e * Real.cos θ)) :=
    Real.continuous_arccos.comp hyc
  have hf'c : Continuous fun θ => Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos θ) :=
    Continuous.div continuous_const (by fun_prop) fun θ => (hd θ).ne'
  have hgc : Continuous fun t => G (Real.cos t) :=
    hG.comp_continuous Real.continuous_cos fun t => ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := Real.pi)
    hfc.continuousOn (fun θ hθ => by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact (hasDerivAt_halfAngle he he1 hθ).hasDerivWithinAt) hf'c.continuousOn hgc.continuousOn
  have hf0 : Real.arccos ((Real.cos 0 - e) / (1 - e * Real.cos 0)) = 0 := by
    rw [Real.cos_zero, mul_one, div_self (by linarith), Real.arccos_one]
  have hfπ : Real.arccos ((Real.cos Real.pi - e) / (1 - e * Real.cos Real.pi)) = Real.pi := by
    rw [Real.cos_pi, show (1 : ℝ) - e * -1 = 1 + e by ring, show (-1 : ℝ) - e = -(1 + e) by ring,
      neg_div, div_self (by linarith), Real.arccos_neg_one]
  simp only [Function.comp, hf0, hfπ] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Real.cos_arccos (hy1 θ).1 (hy1 θ).2]

/-- The shear integrand at unit strength as a function of `y = cos t`. -/
noncomputable def shearCos (K P A A₁ x₀ m e y : ℝ) : ℝ :=
  shearNumerator 1 0 K P A A₁ (m * (1 + e * y)) /
    ((m * (1 + e * y) * 1 - A ^ 2) ^ 2 * Real.sqrt (m * (1 + e * y) - x₀))

/-- The shear integrand after the half-angle substitution. -/
noncomputable def shearAngle (K P A A₁ x₀ m e θ : ℝ) : ℝ :=
  shearCos K P A A₁ x₀ m e ((Real.cos θ - e) / (1 - e * Real.cos θ)) *
    (Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos θ))

/-- The shear integral in the angle variable. -/
theorem shearIntegral_eq_angle (h : UnitJoin K P A x₀ a b)
    (hpath : IsShapePath K P A K₁ P₁ A₁ x₀ a b m e v) :
    shearIntegral 1 0 K P A A₁ x₀ a b =
      ∫ θ in (0 : ℝ)..Real.pi, shearAngle K P A A₁ x₀ (m 0) (e 0) θ := by
  obtain ⟨he0, he0', hv0, hm0⟩ := shape_zero_mem h hpath
  have hab : a < b := h.a_lt.trans h.lt_b
  have ha := h.a_pos
  have hx₀ := h.x₀_neg
  have hab0 : a + b ≠ 0 := by linarith
  have hba0 : b + a ≠ 0 := by linarith
  have hxm : ∀ t, meridianX a b t = m 0 * (1 + e 0 * Real.cos t) := fun t => by
    unfold meridianX
    rw [hpath.m_zero, hpath.e_zero]
    field_simp
    ring
  have hma : m 0 * (1 - e 0) = a := by
    rw [hpath.m_zero, hpath.e_zero]
    field_simp
    ring
  have hlow : ∀ y ∈ Set.Icc (-1 : ℝ) 1, a ≤ m 0 * (1 + e 0 * y) := fun y hy => by
    have : 0 ≤ m 0 * e 0 * (y + 1) := mul_nonneg (by positivity) (by linarith [hy.1])
    nlinarith
  have hG : ContinuousOn (shearCos K P A A₁ x₀ (m 0) (e 0)) (Set.Icc (-1) 1) := by
    have hnum : Continuous fun y => shearNumerator 1 0 K P A A₁ (m 0 * (1 + e 0 * y)) := by
      unfold shearNumerator; fun_prop
    have hden : Continuous fun y => (m 0 * (1 + e 0 * y) * 1 - A ^ 2) ^ 2 *
        Real.sqrt (m 0 * (1 + e 0 * y) - x₀) := by fun_prop
    refine hnum.continuousOn.div hden.continuousOn fun y hy => ?_
    have h1 := hlow y hy
    have h2 : 0 < m 0 * (1 + e 0 * y) * 1 - A ^ 2 := by linarith [h.gap]
    have h3 : 0 < Real.sqrt (m 0 * (1 + e 0 * y) - x₀) := Real.sqrt_pos.mpr (by linarith)
    positivity
  unfold shearAngle
  rw [← integral_halfAngle he0 he0' hG]
  unfold shearIntegral shearCos
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [hxm]

/-- `∂_θ U(e, θ)`. -/
noncomputable def angleUd (e θ : ℝ) : ℝ :=
  -((1 - e ^ 2) * (e * Real.sin θ)) / (1 - e * Real.cos θ) ^ 2

theorem hasDerivAt_angleU_angle {e θ : ℝ} (he : 0 < e) (he1 : e < 1) :
    HasDerivAt (fun θ => angleU e θ) (angleUd e θ) θ := by
  have hd : 0 < 1 - e * Real.cos θ := by
    have := Real.cos_le_one θ; have := Real.neg_one_le_cos θ; nlinarith
  have h2 : HasDerivAt (fun θ => 1 - e * Real.cos θ) (e * Real.sin θ) θ :=
    (((Real.hasDerivAt_cos θ).const_mul e).const_sub 1).congr_deriv (by ring)
  unfold angleU angleUd
  exact ((hasDerivAt_const θ (1 - e ^ 2)).div h2 hd.ne').congr_deriv (by ring)

theorem angleU_ge {e : ℝ} (he : 0 < e) (he1 : e < 1) (θ : ℝ) : 1 - e ≤ angleU e θ := by
  have hc := Real.cos_le_one θ
  have hc' := Real.neg_one_le_cos θ
  have hd : 0 < 1 - e * Real.cos θ := by nlinarith
  have : 0 ≤ (1 - e) * (e * (Real.cos θ + 1)) := mul_nonneg (by linarith) (mul_nonneg he.le (by linarith))
  unfold angleU
  rw [le_div_iff₀ hd]
  linarith

/-- The boundary term for the shear in the angle variable, with `α = A²/m`. -/
noncomputable def shearBoundary (P m e v e₁ θ : ℝ) : ℝ :=
  e₁ * (-(P ^ 3 * m ^ 2 * v ^ 2 / 8) * Real.sin θ /
      (Real.sqrt v * (angleU e θ - P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4) *
        Real.sqrt (v + angleU e θ)) +
    P / (2 * (e ^ 2 - 1)) * Real.sqrt v * Real.sin θ / Real.sqrt (v + angleU e θ))

/-- The `θ`-derivative of `shearBoundary`. -/
noncomputable def shearBoundaryD (P m e v e₁ θ : ℝ) : ℝ :=
  e₁ * (-(P ^ 3 * m ^ 2 * v ^ 2 / 8) / Real.sqrt v *
      (Real.cos θ / ((angleU e θ - P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4) *
          Real.sqrt (v + angleU e θ)) -
        Real.sin θ * angleUd e θ / ((angleU e θ - P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4) ^ 2 *
          Real.sqrt (v + angleU e θ)) -
        Real.sin θ * angleUd e θ / (2 * (angleU e θ - P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4) *
          Real.sqrt (v + angleU e θ) ^ 3)) +
    P / (2 * (e ^ 2 - 1)) * Real.sqrt v *
      (Real.cos θ / Real.sqrt (v + angleU e θ) -
        Real.sin θ * angleUd e θ / (2 * Real.sqrt (v + angleU e θ) ^ 3)))

theorem hasDerivAt_shearBoundary {P m e v e₁ θ : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v)
    (hα : P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4 < 1 - e) :
    HasDerivAt (shearBoundary P m e v e₁) (shearBoundaryD P m e v e₁ θ) θ := by
  have hU := hasDerivAt_angleU_angle (θ := θ) he he1
  have hUge := angleU_ge he he1 θ
  have hq : 0 < v + angleU e θ := by linarith
  have hW := (hU.const_add v).sqrt hq.ne'
  have hW0 := Real.sqrt_pos.mpr hq
  have hsv := Real.sqrt_pos.mpr hv
  have hUα : 0 < angleU e θ - P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4 := by linarith
  have he2 : e ^ 2 - 1 ≠ 0 := by nlinarith
  have h1 := ((Real.hasDerivAt_sin θ).const_mul (-(P ^ 3 * m ^ 2 * v ^ 2 / 8))).div
    (((hU.sub_const (P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4)).const_mul (Real.sqrt v)).fun_mul hW)
    (by positivity)
  have h2 := ((Real.hasDerivAt_sin θ).const_mul (P / (2 * (e ^ 2 - 1)) * Real.sqrt v)).div hW
    hW0.ne'
  refine ((h1.fun_add h2).const_mul e₁).congr_deriv ?_
  unfold shearBoundaryD
  set U := angleU e θ
  set α := P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4
  set W := Real.sqrt (v + U)
  set s := Real.sqrt v
  have hUα' := hUα.ne'
  field_simp
  ring

-- The rational identity needs more than the default 200000 heartbeats for `field_simp`.
set_option maxHeartbeats 400000 in
/-- **Pointwise shear identity.** Under the shape equations, their linearization and the unit
profile equations, the shear integrand after the half-angle substitution is
`P/2 · (∂_e R e₁ + ∂_v R v₁)` plus the derivative of the explicit boundary term
`shearBoundary`. A rational identity in `cos θ`, `sin² θ`, `√v`, `√(v + U)`, `√m`, `√(1-e²)`.
Proof: solve the rows for the jets, write `m = sm²`, `v = sv²`, `U = W² - v` and `cos θ`
through `U`; then the identity is polynomial modulo `hS2`. -/
theorem shear_pointwise {K P A A₁ x₀ m e v P₁ m₁ e₁ v₁ : ℝ} (hP : 0 < P) (hm : 0 < m)
    (he : 0 < e) (he1 : e < 1) (hv : 0 < v) (hA : 0 < A) (hv2e : v < 2 * e)
    (hgap : A ^ 2 < m * (1 - e)) (hx₀ : x₀ = -(m * v))
    (hS1 : 4 * K = P * m * (2 - v)) (hS2 : P ^ 2 * m ^ 2 * (v ^ 2 + 4 * v + 4 * e ^ 2) = 16)
    (hS3 : 4 * A ^ 2 = P ^ 2 * m ^ 3 * v * (1 - e ^ 2))
    (hD3 : 4 * (2 * A * A₁) = 2 * P * P₁ * m ^ 3 * v * (1 - e ^ 2) +
      3 * P ^ 2 * m ^ 2 * m₁ * v * (1 - e ^ 2) + P ^ 2 * m ^ 3 * v₁ * (1 - e ^ 2) -
      2 * P ^ 2 * m ^ 3 * v * e * e₁)
    (hP₁ : P₁ = 3 / 2 * P ^ 2)
    (R1 : m * v * e₁ + e * (2 + v) * m₁ = 0)
    (R0 : m * v₁ * (2 + v) + m₁ * v * (1 + v) - 2 * m * e * e₁ - 2 * e ^ 2 * m₁ = 0)
    (R2 : P * m ^ 2 * (v ^ 2 - 4 * e ^ 2) * e₁ = 8 * e * (v + 2)) (θ : ℝ) :
    shearAngle K P A A₁ x₀ m e θ =
      P / 2 * (angleRe e v θ * e₁ + angleRv e v θ * v₁) + shearBoundaryD P m e v e₁ θ := by
  subst hP₁ hx₀
  have hA0 := hA.ne'
  have hm0 := hm.ne'
  have hP0 := hP.ne'
  have he0 := he.ne'
  have h2v : (2 + v) ≠ 0 := by linarith
  have hv0 := hv.ne'
  have hv4 : v ^ 2 - 4 * e ^ 2 ≠ 0 := by nlinarith
  have hc := Real.cos_le_one θ
  have hc' := Real.neg_one_le_cos θ
  have hd : 0 < 1 - e * Real.cos θ := by nlinarith
  have hU := angleU_ge he he1 θ
  have hq : 0 < v + angleU e θ := by linarith
  -- the first jets
  obtain rfl : A₁ = (2 * P * (3 / 2 * P ^ 2) * m ^ 3 * v * (1 - e ^ 2) +
      3 * P ^ 2 * m ^ 2 * m₁ * v * (1 - e ^ 2) + P ^ 2 * m ^ 3 * v₁ * (1 - e ^ 2) -
      2 * P ^ 2 * m ^ 3 * v * e * e₁) / (8 * A) := by
    field_simp; linarith
  obtain rfl : v₁ = (2 * m * e * e₁ + 2 * e ^ 2 * m₁ - m₁ * v * (1 + v)) / (m * (2 + v)) := by
    field_simp; linarith
  obtain rfl : m₁ = -(m * v * e₁) / (e * (2 + v)) := by
    field_simp; linarith
  obtain rfl : e₁ = 8 * e * (v + 2) / (P * m ^ 2 * (v ^ 2 - 4 * e ^ 2)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hP0 (pow_ne_zero 2 hm0)) hv4)]; linarith
  obtain rfl : K = P * m * (2 - v) / 4 := by linarith
  -- radicals
  have hsUd : Real.sin θ * angleUd e θ =
      -((1 - e ^ 2) * e * (1 - Real.cos θ ^ 2)) / (1 - e * Real.cos θ) ^ 2 := by
    unfold angleUd
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by rw [Real.sin_sq]]
    ring
  have hy : 1 + e * ((Real.cos θ - e) / (1 - e * Real.cos θ)) = angleU e θ := by
    unfold angleU; field_simp; ring
  have hsq : Real.sqrt (m * angleU e θ - -(m * v)) = Real.sqrt m * Real.sqrt (v + angleU e θ) := by
    rw [← Real.sqrt_mul hm.le]; congr 1; ring
  have hse : Real.sqrt (1 - e ^ 2) = 2 * A / (P * m * Real.sqrt m * Real.sqrt v) := by
    have hsm := Real.sq_sqrt hm.le
    have hsv := Real.sq_sqrt hv.le
    have hsm0 := Real.sqrt_pos.mpr hm
    have hsv0 := Real.sqrt_pos.mpr hv
    rw [eq_div_iff (by positivity)]
    have he2 : 0 < 1 - e ^ 2 := by nlinarith
    have hse0 := Real.sqrt_pos.mpr he2
    have hse2 := Real.sq_sqrt he2.le
    have h1 : (Real.sqrt (1 - e ^ 2) * (P * m * Real.sqrt m * Real.sqrt v)) ^ 2 = (2 * A) ^ 2 := by
      rw [mul_pow, hse2, mul_pow, mul_pow, mul_pow, hsm, hsv]; linear_combination (-1) * hS3
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have hW2 := Real.sq_sqrt hq.le
  unfold shearAngle shearCos shearNumerator angleRe angleRv angleUe shearBoundaryD
  rw [hy, hsq, hse, hsUd]
  have hUC : angleU e θ * (1 - e * Real.cos θ) = 1 - e ^ 2 := by unfold angleU; field_simp
  have hsm0 := Real.sqrt_pos.mpr hm
  have hsv0 := Real.sqrt_pos.mpr hv
  have hsm := Real.sq_sqrt hm.le
  have hsv := Real.sq_sqrt hv.le
  have hW0 : 0 < Real.sqrt (v + angleU e θ) := Real.sqrt_pos.mpr hq
  generalize Real.sqrt (v + angleU e θ) = W at hW0 hW2 ⊢
  generalize angleU e θ = U at hU hq hW2 hUC ⊢
  generalize Real.cos θ = C at hc hc' hd hUC ⊢
  generalize Real.sqrt m = sm at hsm0 hsm ⊢
  generalize Real.sqrt v = sv at hsv0 hsv ⊢
  subst hsm hsv
  obtain rfl : U = W ^ 2 - sv ^ 2 := by linarith
  have hU0 : W ^ 2 - sv ^ 2 ≠ 0 := (by linarith : (0 : ℝ) < W ^ 2 - sv ^ 2).ne'
  obtain rfl : C = (W ^ 2 - sv ^ 2 - (1 - e ^ 2)) / (e * (W ^ 2 - sv ^ 2)) := by
    rw [eq_div_iff (mul_ne_zero he0 hU0)]; linarith
  clear hc hc' hd hq hy hsq hse hsUd R1 R0 R2 hD3 hS1
  have he21 : e ^ 2 - 1 ≠ 0 := by nlinarith
  have h1e2 : 1 - e ^ 2 ≠ 0 := by nlinarith
  have hDpos : 0 < sm ^ 2 * (W ^ 2 - sv ^ 2) - A ^ 2 := by nlinarith
  have hD0 := hDpos.ne'
  have h1eC : 1 - e * ((W ^ 2 - sv ^ 2 - (1 - e ^ 2)) / (e * (W ^ 2 - sv ^ 2))) =
      (1 - e ^ 2) / (W ^ 2 - sv ^ 2) := by field_simp; ring
  have hα : P ^ 2 * (sm ^ 2) ^ 2 * sv ^ 2 * (1 - e ^ 2) / 4 = A ^ 2 / sm ^ 2 := by
    rw [eq_div_iff hm0]; linear_combination (-1/4 : ℝ) * hS3
  have hUα : W ^ 2 - sv ^ 2 - A ^ 2 / sm ^ 2 = (sm ^ 2 * (W ^ 2 - sv ^ 2) - A ^ 2) / sm ^ 2 := by
    field_simp
  rw [h1eC, hα, hUα, show sv ^ 2 + (W ^ 2 - sv ^ 2) = W ^ 2 by ring,
    show sm ^ 2 * (W ^ 2 - sv ^ 2) * 1 - A ^ 2 = sm ^ 2 * (W ^ 2 - sv ^ 2) - A ^ 2 by ring]
  generalize hD : sm ^ 2 * (W ^ 2 - sv ^ 2) - A ^ 2 = D at hD0 ⊢
  have hv4' : sv ^ 4 - e ^ 2 * 4 ≠ 0 := by
    intro h0; apply hv4; linear_combination h0
  field_simp
  subst hD
  generalize A ^ 2 = Asq at hS3 ⊢
  obtain rfl : Asq = P ^ 2 * (sm ^ 2) ^ 3 * sv ^ 2 * (1 - e ^ 2) / 4 := by linarith
  linear_combination (8*P*sm^4*sv^2*(W - sv)^2*(W + sv)^2*(e - 1)^2*(e + 1)^2*(sv^2 + 2)*(P^2*W^2*e^2*sm^4*sv^4 + 2*P^2*W^2*e^2*sm^4*sv^2 - P^2*W^2*sm^4*sv^4 - 2*P^2*W^2*sm^4*sv^2 + 2*P^2*e^4*sm^4*sv^2 - 2*P^2*e^2*sm^4*sv^6 - 4*P^2*e^2*sm^4*sv^4 - 4*P^2*e^2*sm^4*sv^2 + 2*P^2*sm^4*sv^6 + 4*P^2*sm^4*sv^4 + 2*P^2*sm^4*sv^2 + 12*W^4*sv^2 + 24*W^4 + 8*W^2*e^2 - 24*W^2*sv^4 - 56*W^2*sv^2 - 24*W^2 - 8*e^2*sv^2 + 8*sv^6 + 16*sv^4 + 8*sv^2)) * hS2

theorem continuous_shearBoundaryD {P m e v e₁ : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v)
    (hα : P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4 < 1 - e) :
    Continuous (shearBoundaryD P m e v e₁) := by
  have hU := continuous_angleU he he1
  have hd : ∀ θ, 0 < 1 - e * Real.cos θ := fun θ => by
    have hc := Real.cos_le_one θ; have hc' := Real.neg_one_le_cos θ; nlinarith
  have hUd : Continuous (angleUd e) := by
    unfold angleUd
    exact Continuous.div (by fun_prop) (by fun_prop) fun θ => (pow_pos (hd θ) 2).ne'
  have hW : Continuous fun θ => Real.sqrt (v + angleU e θ) := by fun_prop
  have hpos : ∀ θ, 0 < angleU e θ - P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4 ∧
      0 < Real.sqrt (v + angleU e θ) := fun θ => by
    have := angleU_ge he he1 θ
    exact ⟨by linarith, Real.sqrt_pos.mpr (by linarith)⟩
  have hD : Continuous fun θ => angleU e θ - P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4 :=
    hU.sub continuous_const
  have q1 : Continuous fun θ => Real.cos θ /
      ((angleU e θ - P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4) * Real.sqrt (v + angleU e θ)) :=
    Real.continuous_cos.div (hD.mul hW) fun θ => (mul_pos (hpos θ).1 (hpos θ).2).ne'
  have q2 : Continuous fun θ => Real.sin θ * angleUd e θ /
      ((angleU e θ - P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4) ^ 2 * Real.sqrt (v + angleU e θ)) :=
    (Real.continuous_sin.mul hUd).div ((hD.pow 2).mul hW)
      fun θ => (mul_pos (pow_pos (hpos θ).1 2) (hpos θ).2).ne'
  have q3 : Continuous fun θ => Real.sin θ * angleUd e θ /
      (2 * (angleU e θ - P ^ 2 * m ^ 2 * v * (1 - e ^ 2) / 4) * Real.sqrt (v + angleU e θ) ^ 3) :=
    (Real.continuous_sin.mul hUd).div ((continuous_const.mul hD).mul (hW.pow 3))
      fun θ => (mul_pos (mul_pos two_pos (hpos θ).1) (pow_pos (hpos θ).2 3)).ne'
  have q4 : Continuous fun θ => Real.cos θ / Real.sqrt (v + angleU e θ) :=
    Real.continuous_cos.div hW fun θ => (hpos θ).2.ne'
  have q5 : Continuous fun θ => Real.sin θ * angleUd e θ / (2 * Real.sqrt (v + angleU e θ) ^ 3) :=
    (Real.continuous_sin.mul hUd).div (continuous_const.mul (hW.pow 3))
      fun θ => (mul_pos two_pos (pow_pos (hpos θ).2 3)).ne'
  unfold shearBoundaryD
  exact continuous_const.mul ((continuous_const.mul ((q1.sub q2).sub q3)).add
    (continuous_const.mul (q4.sub q5)))

theorem deriv_returnShape_e {e v : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v) :
    deriv (fun e' => returnShape e' v) e = ∫ θ in (0 : ℝ)..Real.pi, angleRe e v θ := by
  rw [← (hasDerivAt_angle_e he he1 hv).deriv]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds he he1] with e' he'
  exact returnShape_eq_angle he'.1 he'.2 hv

theorem deriv_returnShape_v {e v : ℝ} (he : 0 < e) (he1 : e < 1) (hv : 0 < v) :
    deriv (fun v' => returnShape e v') v = ∫ θ in (0 : ℝ)..Real.pi, angleRv e v θ := by
  rw [← (hasDerivAt_angle_v he he1 hv).deriv]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hv] with v' hv'
  exact returnShape_eq_angle he he1 hv'

/-- Under the unit profile equations the shear integral is the derivative of the family return
angle along the shape path:
`DΘ_fam(θ₀) θ₁ = DΘ̃(e₀, v₀)(e₁, v₁)`, and `shearIntegral = P/2 · DΘ_fam(θ₀) θ₁`.
Proof: the half-angle substitution (`shearIntegral_eq_angle`), the pointwise identity
`shear_pointwise` with the explicit boundary term `shearBoundary` (zero at `0` and `π`), and
`Θ̃ = ∫ angleR` (`returnShape_eq_angle`) for the derivatives. -/
theorem lemmaT_shear (h : UnitJoin K P A x₀ a b) (hrows : ProfileRows 1 0 K P A K₁ P₁ A₁)
    (hpath : IsShapePath K P A K₁ P₁ A₁ x₀ a b m e v) :
    shearIntegral 1 0 K P A A₁ x₀ a b =
      P / 2 * (deriv (fun e' => returnShape e' (v 0)) (e 0) * deriv e 0 +
        deriv (fun v' => returnShape (e 0) v') (v 0) * deriv v 0) := by
  obtain ⟨he0, he0', hv0, hm0⟩ := shape_zero_mem h hpath
  obtain ⟨hS1, hS2, hS3, -, -, hD3⟩ := shapePath_lin h hpath
  obtain ⟨hR1, hR0⟩ := shapePath_relations h hrows hpath
  obtain ⟨hP₁, hR2, hv2e, hgap, hx₀⟩ := shapePath_data h hrows hpath
  have hP := h.P_pos
  have hα : P ^ 2 * m 0 ^ 2 * v 0 * (1 - e 0 ^ 2) / 4 < 1 - e 0 := by
    have h' : m 0 * (P ^ 2 * m 0 ^ 2 * v 0 * (1 - e 0 ^ 2) / 4) < m 0 * (1 - e 0) := by
      nlinarith
    exact lt_of_mul_lt_mul_left h' hm0.le
  have hint : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 Real.pi :=
    fun hf => hf.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => angleRe (e 0) (v 0) θ * deriv e 0) volume 0 Real.pi :=
    hint ((continuous_angleRe he0 he0' hv0).mul continuous_const)
  have i4 : IntervalIntegrable (fun θ => angleRv (e 0) (v 0) θ * deriv v 0) volume 0 Real.pi :=
    hint ((continuous_angleRv he0 he0' hv0).mul continuous_const)
  have i1 : IntervalIntegrable (fun θ => P / 2 * (angleRe (e 0) (v 0) θ * deriv e 0 +
      angleRv (e 0) (v 0) θ * deriv v 0)) volume 0 Real.pi :=
    hint (continuous_const.mul (((continuous_angleRe he0 he0' hv0).mul continuous_const).add
      ((continuous_angleRv he0 he0' hv0).mul continuous_const)))
  have i2 : IntervalIntegrable (shearBoundaryD P (m 0) (e 0) (v 0) (deriv e 0)) volume 0
      Real.pi := hint (continuous_shearBoundaryD he0 he0' hv0 hα)
  rw [shearIntegral_eq_angle h hpath,
    intervalIntegral.integral_congr (fun θ _ => shear_pointwise hP hm0 he0 he0' hv0 h.A_pos hv2e
      hgap hx₀ hS1 hS2 hS3 hD3 hP₁ hR1 hR0 hR2 θ),
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hasDerivAt_shearBoundary he0 he0' hv0 hα) i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add i3 i4,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    deriv_returnShape_e he0 he0' hv0, deriv_returnShape_v he0 he0' hv0]
  simp [shearBoundary]

/-! ### Shape coordinates by the inverse function theorem -/

/-- The linearization of the shape map along any differentiable path, in polynomial form. -/
theorem shape_lin_core {m e v : ℝ → ℝ} {m₁ e₁ v₁ K₁ P₁ a₁ : ℝ}
    (hmd : HasDerivAt m m₁ 0) (hed : HasDerivAt e e₁ 0) (hvd : HasDerivAt v v₁ 0)
    (hm0 : 0 < m 0) (hX0 : 0 < e 0 ^ 2 + v 0 + v 0 ^ 2 / 4)
    (hK : HasDerivAt (fun s => shapeK (e s) (v s)) K₁ 0)
    (hP : HasDerivAt (fun s => shapeP (m s) (e s) (v s)) P₁ 0)
    (hA : HasDerivAt (fun s => shapeA2 (m s) (e s) (v s)) a₁ 0) :
    4 * K₁ = (P₁ * m 0 + shapeP (m 0) (e 0) (v 0) * m₁) * (2 - v 0) -
        shapeP (m 0) (e 0) (v 0) * m 0 * v₁ ∧
      2 * shapeP (m 0) (e 0) (v 0) * P₁ * m 0 ^ 2 * (v 0 ^ 2 + 4 * v 0 + 4 * e 0 ^ 2) +
        2 * shapeP (m 0) (e 0) (v 0) ^ 2 * m 0 * m₁ * (v 0 ^ 2 + 4 * v 0 + 4 * e 0 ^ 2) +
        shapeP (m 0) (e 0) (v 0) ^ 2 * m 0 ^ 2 * (2 * v 0 * v₁ + 4 * v₁ + 8 * e 0 * e₁) = 0 ∧
      4 * a₁ = 2 * shapeP (m 0) (e 0) (v 0) * P₁ * m 0 ^ 3 * v 0 * (1 - e 0 ^ 2) +
        3 * shapeP (m 0) (e 0) (v 0) ^ 2 * m 0 ^ 2 * m₁ * v 0 * (1 - e 0 ^ 2) +
        shapeP (m 0) (e 0) (v 0) ^ 2 * m 0 ^ 3 * v₁ * (1 - e 0 ^ 2) -
        2 * shapeP (m 0) (e 0) (v 0) ^ 2 * m 0 ^ 3 * v 0 * e 0 * e₁ := by
  have hmpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < m s :=
    continuousAt_const.eventually_lt hmd.continuousAt hm0
  have hXc : ContinuousAt (fun s => e s ^ 2 + v s + v s ^ 2 / 4) 0 :=
    ((hed.continuousAt.pow 2).add hvd.continuousAt).add ((hvd.continuousAt.pow 2).div_const 4)
  have hXpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < e s ^ 2 + v s + v s ^ 2 / 4 :=
    continuousAt_const.eventually_lt hXc hX0
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), _ := (hmpos.and hXpos).mono fun s hs => shape_poly hs.1 hs.2
  set P := shapeP (m 0) (e 0) (v 0)
  have g1 : HasDerivAt (fun s => shapeP (m s) (e s) (v s) * m s * (2 - v s))
      ((P₁ * m 0 + P * m₁) * (2 - v 0) - P * m 0 * v₁) 0 :=
    ((hP.fun_mul hmd).fun_mul (hvd.const_sub 2)).congr_deriv (by ring)
  have g2 : HasDerivAt (fun s => shapeP (m s) (e s) (v s) ^ 2 * m s ^ 2 *
      (v s ^ 2 + 4 * v s + 4 * e s ^ 2))
      (2 * P * P₁ * m 0 ^ 2 * (v 0 ^ 2 + 4 * v 0 + 4 * e 0 ^ 2) +
        2 * P ^ 2 * m 0 * m₁ * (v 0 ^ 2 + 4 * v 0 + 4 * e 0 ^ 2) +
        P ^ 2 * m 0 ^ 2 * (2 * v 0 * v₁ + 4 * v₁ + 8 * e 0 * e₁)) 0 :=
    (((hasDerivAt_sq' hP).fun_mul (hasDerivAt_sq' hmd)).fun_mul
      (((hasDerivAt_sq' hvd).fun_add (hvd.const_mul 4)).fun_add
        ((hasDerivAt_sq' hed).const_mul 4))).congr_deriv (by ring)
  have g3 : HasDerivAt (fun s => shapeP (m s) (e s) (v s) ^ 2 * m s ^ 3 * v s * (1 - e s ^ 2))
      (2 * P * P₁ * m 0 ^ 3 * v 0 * (1 - e 0 ^ 2) +
        3 * P ^ 2 * m 0 ^ 2 * m₁ * v 0 * (1 - e 0 ^ 2) +
        P ^ 2 * m 0 ^ 3 * v₁ * (1 - e 0 ^ 2) -
        2 * P ^ 2 * m 0 ^ 3 * v 0 * e 0 * e₁) 0 :=
    ((((hasDerivAt_sq' hP).fun_mul (hasDerivAt_cube' hmd)).fun_mul hvd).fun_mul
      ((hasDerivAt_sq' hed).const_sub 1)).congr_deriv (by ring)
  refine ⟨(hK.const_mul 4).unique (g1.congr_of_eventuallyEq (hev.mono fun s hs => hs.1)),
    ((hasDerivAt_const (0 : ℝ) (16 : ℝ)).unique
      (g2.congr_of_eventuallyEq (hev.mono fun s hs => hs.2.1.symm))).symm,
    (hA.const_mul 4).unique (g3.congr_of_eventuallyEq (hev.mono fun s hs => hs.2.2))⟩

/-- The kernel of `D𝒱` is trivial: `det = 16 e m² (1 + v - e)(1 + v + e)`. -/
theorem shape_kernel {P m e v m₁ e₁ v₁ : ℝ} (hP : P ≠ 0) (hm : m ≠ 0) (he : e ≠ 0)
    (h1 : 1 + v - e ≠ 0) (h2 : 1 + v + e ≠ 0)
    (hD1 : 4 * 0 = (0 * m + P * m₁) * (2 - v) - P * m * v₁)
    (hD2 : 2 * P * 0 * m ^ 2 * (v ^ 2 + 4 * v + 4 * e ^ 2) +
      2 * P ^ 2 * m * m₁ * (v ^ 2 + 4 * v + 4 * e ^ 2) +
      P ^ 2 * m ^ 2 * (2 * v * v₁ + 4 * v₁ + 8 * e * e₁) = 0)
    (hD3 : 4 * 0 = 2 * P * 0 * m ^ 3 * v * (1 - e ^ 2) +
      3 * P ^ 2 * m ^ 2 * m₁ * v * (1 - e ^ 2) + P ^ 2 * m ^ 3 * v₁ * (1 - e ^ 2) -
      2 * P ^ 2 * m ^ 3 * v * e * e₁) :
    m₁ = 0 ∧ e₁ = 0 ∧ v₁ = 0 := by
  have r1 : (2 - v) * m₁ - m * v₁ = 0 := by
    have : P * ((2 - v) * m₁ - m * v₁) = 0 := by linear_combination -hD1
    exact (mul_eq_zero.mp this).resolve_left hP
  have r2 : 2 * (v ^ 2 + 4 * v + 4 * e ^ 2) * m₁ + m * (2 * v + 4) * v₁ + 8 * m * e * e₁ = 0 := by
    have : (P ^ 2 * m) * (2 * (v ^ 2 + 4 * v + 4 * e ^ 2) * m₁ + m * (2 * v + 4) * v₁ +
        8 * m * e * e₁) = 0 := by linear_combination hD2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (pow_ne_zero 2 hP) hm)
  have r3 : 3 * v * (1 - e ^ 2) * m₁ + m * (1 - e ^ 2) * v₁ - 2 * m * v * e * e₁ = 0 := by
    have : (P ^ 2 * m ^ 2) * (3 * v * (1 - e ^ 2) * m₁ + m * (1 - e ^ 2) * v₁ -
        2 * m * v * e * e₁) = 0 := by linear_combination -hD3
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (pow_ne_zero 2 hP) (pow_ne_zero 2 hm))
  have hdet : 16 * e * m ^ 2 * (-e + v + 1) * (e + v + 1) ≠ 0 := by
    have h1' : -e + v + 1 ≠ 0 := by intro h; exact h1 (by linarith)
    have h2' : e + v + 1 ≠ 0 := by intro h; exact h2 (by linarith)
    have := pow_ne_zero 2 hm
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, not_or]
    tauto
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hdet, (mul_eq_zero.mp ?_).resolve_left hdet,
    (mul_eq_zero.mp ?_).resolve_left hdet⟩
  · linear_combination (4*e*m^2*(-2*e^2 + v^2 + 2*v + 2)) * r1 + (2*e*m^2*v) * r2 + (8*e*m^2) * r3
  · linear_combination (-4*m*(e - 1)*(e + 1)*(-2*e^2 + v^2 + v)) * r1 +
      (-2*m*(e - 1)*(e + 1)*(v + 1)) * r2 + (-8*m*(e^2 + v + 1)) * r3
  · linear_combination (-4*e*m*v*(-2*e^2 + v^2 + 4*v + 6)) * r1 + (-2*e*m*v*(v - 2)) * r2 +
      (-8*e*m*(v - 2)) * r3

/-- The shape map at the shape of the roots (Vieta, by Lagrange interpolation on the three roots). -/
theorem unitJoin_shape (h : UnitJoin K P A x₀ a b) :
    shapeK ((b - a) / (b + a)) (-2 * x₀ / (a + b)) = K ∧
      shapeP ((a + b) / 2) ((b - a) / (b + a)) (-2 * x₀ / (a + b)) = P ∧
      shapeA2 ((a + b) / 2) ((b - a) / (b + a)) (-2 * x₀ / (a + b)) = A ^ 2 := by
  have hP := h.P_pos
  have ha := h.a_pos
  have hab : a < b := h.a_lt.trans h.lt_b
  have hx := h.x₀_neg
  have c0 := (h.roots x₀).mpr (Or.inl rfl)
  have ca := (h.roots a).mpr (Or.inr (Or.inl rfl))
  have cb := (h.roots b).mpr (Or.inr (Or.inr rfl))
  unfold cubic at c0 ca cb
  have hV : (a - x₀) * (b - x₀) * (b - a) ≠ 0 := by
    have : 0 < (a - x₀) * (b - x₀) * (b - a) := by
      have := mul_pos (mul_pos (by linarith : 0 < a - x₀) (by linarith : 0 < b - x₀))
        (by linarith : 0 < b - a)
      exact this
    exact this.ne'
  have T1 : 4 * K - P * (x₀ + a + b) = 0 := by
    have : P * ((a - x₀) * (b - x₀) * (b - a)) * (4 * K - P * (x₀ + a + b)) = 0 := by
      linear_combination 4 * (b - a) * c0 - 4 * (b - x₀) * ca + 4 * (a - x₀) * cb
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hP.ne' hV)
  have T2 : 4 * K ^ 2 - 4 - P ^ 2 * (x₀ * a + x₀ * b + a * b) = 0 := by
    have : ((a - x₀) * (b - x₀) * (b - a)) * (4 * K ^ 2 - 4 - P ^ 2 * (x₀ * a + x₀ * b + a * b)) = 0 := by
      linear_combination 4 * (a + b) * (b - a) * c0 - 4 * (x₀ + b) * (b - x₀) * ca +
        4 * (x₀ + a) * (a - x₀) * cb
    exact (mul_eq_zero.mp this).resolve_left hV
  have T3 : 4 * A ^ 2 + P ^ 2 * (x₀ * a * b) = 0 := by
    have : ((a - x₀) * (b - x₀) * (b - a)) * (4 * A ^ 2 + P ^ 2 * (x₀ * a * b)) = 0 := by
      linear_combination -4 * a * b * (b - a) * c0 + 4 * x₀ * b * (b - x₀) * ca -
        4 * x₀ * a * (a - x₀) * cb
    exact (mul_eq_zero.mp this).resolve_left hV
  have hab0 : a + b ≠ 0 := by linarith
  have hq : 0 < 4 / (P * (a + b)) := div_pos (by norm_num) (mul_pos hP (by linarith))
  have hpoly : P ^ 2 * ((b - a) ^ 2 - 2 * x₀ * (a + b) + x₀ ^ 2) = 16 := by
    linear_combination 4 * T2 - (4 * K + P * (x₀ + a + b)) * T1
  have hX : ((b - a) / (b + a)) ^ 2 + -2 * x₀ / (a + b) + (-2 * x₀ / (a + b)) ^ 2 / 4 =
      (4 / (P * (a + b))) ^ 2 := by
    have e1 : ((b - a) / (b + a)) ^ 2 + -2 * x₀ / (a + b) + (-2 * x₀ / (a + b)) ^ 2 / 4 =
        ((b - a) ^ 2 - 2 * x₀ * (a + b) + x₀ ^ 2) / (a + b) ^ 2 := by
      rw [add_comm b a]
      field_simp
      ring
    have e2 : (4 / (P * (a + b))) ^ 2 = 16 / (P ^ 2 * (a + b) ^ 2) := by
      rw [div_pow, mul_pow]
      norm_num
    rw [e1, e2, ← hpoly, mul_div_mul_left _ _ (pow_ne_zero 2 hP.ne')]
  have hL : shapeL ((b - a) / (b + a)) (-2 * x₀ / (a + b)) = P * (a + b) / 4 := by
    unfold shapeL
    rw [hX, Real.sqrt_sq hq.le, inv_div]
  unfold shapeK shapeP shapeA2
  rw [hL]
  refine ⟨?_, ?_, ?_⟩
  · rw [show P * (a + b) / 4 * (1 - -2 * x₀ / (a + b) / 2) = P * (x₀ + a + b) / 4 by
      field_simp
      ring]
    linarith
  · field_simp
    norm_num
  · rw [show (a + b) / 2 * (P * (a + b) / 4) ^ 2 * (-2 * x₀ / (a + b)) *
        (1 - ((b - a) / (b + a)) ^ 2) = -(P ^ 2 * (x₀ * a * b)) / 4 by
      rw [add_comm b a]
      field_simp
      ring]
    linarith

/-- By the inverse function theorem the shape map `𝒱` is a local diffeomorphism
at the shape of the roots (its derivative has trivial kernel, `shape_kernel`), so the line
`θ₀ + s θ₁` lifts to a shape path. -/
theorem exists_shapePath (h : UnitJoin K P A x₀ a b) (K₁ P₁ A₁ : ℝ) :
    ∃ m e v : ℝ → ℝ, IsShapePath K P A K₁ P₁ A₁ x₀ a b m e v := by
  have hP := h.P_pos
  have ha := h.a_pos
  have hab : a < b := h.a_lt.trans h.lt_b
  have hx := h.x₀_neg
  obtain ⟨hK0, hP0, hA0⟩ := unitJoin_shape h
  have hm₀ : 0 < (a + b) / 2 := by linarith
  have he₀ : 0 < (b - a) / (b + a) := div_pos (by linarith) (by linarith)
  have he₀' : (b - a) / (b + a) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hv₀ : 0 < -2 * x₀ / (a + b) := div_pos (by linarith) (by linarith)
  set m₀ := (a + b) / 2
  set e₀ := (b - a) / (b + a)
  set v₀ := -2 * x₀ / (a + b)
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (shapeK p.2.1 p.2.2, shapeP p.1 p.2.1 p.2.2, shapeA2 p.1 p.2.1 p.2.2)
  let p₀ : ℝ × ℝ × ℝ := (m₀, e₀, v₀)
  have hX0 : 0 < e₀ ^ 2 + v₀ + v₀ ^ 2 / 4 := by positivity
  have hFc : ContDiffAt ℝ 1 F p₀ := by
    have hX : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2 + p.2.2 + p.2.2 ^ 2 / 4) p₀ := by
      fun_prop
    have hS : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => Real.sqrt (p.2.1 ^ 2 + p.2.2 + p.2.2 ^ 2 / 4))
        p₀ := hX.sqrt hX0.ne'
    have hL : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => shapeL p.2.1 p.2.2) p₀ :=
      hS.inv (Real.sqrt_pos.mpr hX0).ne'
    have hm : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => p.1) p₀ := contDiffAt_fst
    have hv : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => p.2.2) p₀ := by fun_prop
    have he : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => p.2.1) p₀ := by fun_prop
    refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
    · exact hL.mul (contDiffAt_const.sub (hv.div_const 2))
    · exact (contDiffAt_const.mul hL).div hm hm₀.ne'
    · exact ((hm.mul (hL.pow 2)).mul hv).mul (contDiffAt_const.sub (he.pow 2))
  have hFd : HasFDerivAt F (fderiv ℝ F p₀) p₀ := (hFc.differentiableAt one_ne_zero).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ F p₀ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hw' : fderiv ℝ F p₀ w = 0 := hw
    have hγ : HasDerivAt (fun t : ℝ => p₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p₀
    have hFγ : HasDerivAt (fun t : ℝ => F (p₀ + t • w)) (fderiv ℝ F p₀ w) 0 :=
      hFd.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hγ (by simp)
    rw [hw'] at hFγ
    have d1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ
    have d23 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ
    have d2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d23
    have d3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d23
    have dm := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    have dev := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
    have de := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) dev
    have dv := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) dev
    simp only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.fst_zero, Prod.snd_zero] at d1 d2 d3 dm de dv
    have key := shape_lin_core (m := fun t => (p₀ + t • w).1) (e := fun t => (p₀ + t • w).2.1)
      (v := fun t => (p₀ + t • w).2.2) dm de dv (by simpa [p₀] using hm₀)
      (by simpa [p₀] using hX0) d1 d2 d3
    simp only [zero_smul, add_zero, p₀] at key
    rw [hP0] at key
    obtain ⟨k1, k2, k3⟩ := key
    obtain ⟨w1, w2, w3⟩ := shape_kernel hP.ne' hm₀.ne' he₀.ne' (by linarith) (by linarith) k1 k2 k3
    exact Prod.ext w1 (Prod.ext w2 w3)
  let Φ : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hΦ : HasFDerivAt F (Φ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) p₀ := by
    have : (Φ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) = fderiv ℝ F p₀ :=
      ContinuousLinearMap.ext fun x => rfl
    rw [this]; exact hFd
  have hn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  set G := hFc.localInverse hΦ hn
  have hG : ContDiffAt ℝ 1 G (F p₀) := hFc.to_localInverse hΦ hn
  have hGF : G (F p₀) = p₀ := hFc.localInverse_apply_image hΦ hn
  have hright : ∀ᶠ y in 𝓝 (F p₀), F (G y) = y :=
    (hFc.hasStrictFDerivAt hΦ hn).eventually_right_inverse
  have hFp₀ : F p₀ = (K, P, A ^ 2) := by
    simp only [F, p₀]
    rw [hK0, hP0, hA0]
  let θ : ℝ → ℝ × ℝ × ℝ := fun s => (K + s * K₁, P + s * P₁, A ^ 2 + s * (2 * A * A₁))
  have hθc : ContDiff ℝ 1 θ := by fun_prop
  have hθ0 : θ 0 = F p₀ := by rw [hFp₀]; simp [θ]
  have hGθ : ContDiffAt ℝ 1 (fun s => G (θ s)) 0 := by
    have hG' := hG
    rw [← hθ0] at hG'
    exact hG'.comp 0 hθc.contDiffAt
  refine ⟨fun s => (G (θ s)).1, fun s => (G (θ s)).2.1, fun s => (G (θ s)).2.2,
    ⟨hGθ.fst, hGθ.snd.fst, hGθ.snd.snd, ?_, ?_, ?_, ?_⟩⟩
  · simp only [hθ0, hGF, p₀, m₀]
  · simp only [hθ0, hGF, p₀, e₀]
  · simp only [hθ0, hGF, p₀, v₀]
  · have ht : Filter.Tendsto θ (𝓝 0) (𝓝 (F p₀)) := by
      rw [← hθ0]; exact hθc.continuous.tendsto 0
    filter_upwards [ht.eventually hright] with s hs
    exact ⟨congrArg Prod.fst hs, congrArg (fun p => p.2.1) hs, congrArg (fun p => p.2.2) hs⟩

/-- **Nonzero shear at unit strength.** Let `P > 0` and `A > 0`. On the closure locus, for first jets
satisfying the unit profile equations, the shear integral is nonzero. If it vanished, `(e₁, v₁)`
would lie in the kernel of the Jacobian of `(Θ̃, Ĉ)`, which is invertible there by
`shape_jacobian_pos`. This would give `e₁ = 0`, contradicting `deriv_e_ne_zero`. -/
theorem claimD_core (hP : 0 < P) (hA : 0 < A)
    (hx₀ : x₀ < 0) (ha : 0 < a) (haK : a < 2 * K / P) (hKb : 2 * K / P < b) (hgap : A ^ 2 < a)
    (hroots : ∀ r, cubic 1 A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (hcl : closureIntegral K P x₀ a b = 0) (hrows : ProfileRows 1 0 K P A K₁ P₁ A₁) :
    shearIntegral 1 0 K P A A₁ x₀ a b ≠ 0 := by
  have h : UnitJoin K P A x₀ a b := ⟨hP, hA, hx₀, ha, haK, hKb, hgap, hroots⟩
  obtain ⟨m, e, v, hpath⟩ := exists_shapePath h K₁ P₁ A₁
  obtain ⟨he0, he0', hv0, -⟩ := shape_zero_mem h hpath
  have hcl' := closureShape_zero h hpath hcl
  have hT1 := lemmaT_shear h hrows hpath
  have hT2 := lemmaT_closure h hrows hpath hcl'
  have hD3 := shape_jacobian_pos he0 he0' hv0 hcl'
  have hD5 := deriv_e_ne_zero h hrows hpath hcl'
  intro h0
  rw [hT1] at h0
  set Θe := deriv (fun e' => returnShape e' (v 0)) (e 0)
  set Θv := deriv (fun v' => returnShape (e 0) v') (v 0)
  set Ce := deriv (fun e' => closureShape e' (v 0)) (e 0)
  set Cv := deriv (fun v' => closureShape (e 0) v') (v 0)
  have hΘ : Θe * deriv e 0 + Θv * deriv v 0 = 0 :=
    (mul_eq_zero.mp h0).resolve_left (by positivity)
  have : (Θe * Cv - Θv * Ce) * deriv e 0 = 0 := by
    linear_combination Cv * hΘ - Θv * hT2
  exact hD5 ((mul_eq_zero.mp this).resolve_left hD3.ne')

/-- Nonvanishing of the shear integral at unit strength for any signs of `P` and `A` (the orientation
lemma). -/
theorem claimD_unit {K P A K₁ P₁ A₁ x₀ a b : ℝ} (hP : P ≠ 0) (hA : A ≠ 0)
    (hx₀ : x₀ < 0) (ha : 0 < a) (haK : a < 2 * K / P) (hKb : 2 * K / P < b) (hgap : A ^ 2 < a)
    (hroots : ∀ r, cubic 1 A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (hcl : closureIntegral K P x₀ a b = 0) (hrows : ProfileRows 1 0 K P A K₁ P₁ A₁) :
    shearIntegral 1 0 K P A A₁ x₀ a b ≠ 0 := by
  -- first `A > 0`, then `P > 0`
  have posA : ∀ {K P A A₁ : ℝ}, 0 < P → A ≠ 0 → a < 2 * K / P → 2 * K / P < b → A ^ 2 < a →
      (∀ r, cubic 1 A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b) → closureIntegral K P x₀ a b = 0 →
      ProfileRows 1 0 K P A K₁ P₁ A₁ → shearIntegral 1 0 K P A A₁ x₀ a b ≠ 0 := by
    intro K P A A₁ hP hA haK hKb hgap hroots hcl hrows
    rcases hA.lt_or_gt with hA' | hA'
    · have h := claimD_core (A := -A) (A₁ := -A₁) hP (neg_pos.mpr hA') hx₀ ha haK hKb
        (by rwa [neg_sq]) (fun r => by rw [cubic_neg_A]; exact hroots r) hcl
        (profileRows_neg_A hrows)
      rw [shearIntegral_neg_A] at h
      exact fun h' => h (by rw [h', neg_zero])
    · exact claimD_core hP hA' hx₀ ha haK hKb hgap hroots hcl hrows
  rcases hP.lt_or_gt with hP' | hP'
  · have hq : 2 * -K / -P = 2 * K / P := by rw [mul_neg, neg_div_neg_eq]
    have h := posA (K := -K) (P := -P) (A₁ := -A₁) (neg_pos.mpr hP') hA (by rwa [hq])
      (by rwa [hq]) hgap (fun r => by rw [cubic_neg_KP]; exact hroots r)
      (by rw [closureIntegral_neg, hcl, neg_zero]) (profileRows_neg_KP hrows)
    rw [shearIntegral_neg_KP] at h
    exact fun h' => h (by rw [h', neg_zero])
  · exact posA hP' hA haK hKb hgap hroots hcl hrows

/-- The shear integral is nonzero at general strength. -/
theorem claimD {F₀ Φ₁ K P A K₁ P₁ A₁ x₀ a b : ℝ} (hF₀ : 0 < F₀) (hP : P ≠ 0) (hA : A ≠ 0)
    (hx₀ : x₀ < 0) (ha : 0 < a) (haK : a < 2 * K / P) (hKb : 2 * K / P < b)
    (hgap : A ^ 2 < a * F₀)
    (hroots : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b)
    (hcl : closureIntegral K P x₀ a b = 0) (hrows : ProfileRows F₀ Φ₁ K P A K₁ P₁ A₁) :
    shearIntegral F₀ Φ₁ K P A A₁ x₀ a b ≠ 0 := by
  have hl := unitScale_sq hF₀
  have hl0 : 0 < unitScale F₀ := unitScale_pos hF₀
  rw [← shearIntegral_unit hF₀]
  have hq : 2 * (unitScale F₀ * K) / (unitScale F₀ * P) = 2 * K / P := by
    field_simp
  refine claimD_unit (mul_ne_zero hl0.ne' hP) (mul_ne_zero hl0.ne' hA) hx₀ ha (by rwa [hq])
    (by rwa [hq]) ?_ ?_ ?_ (profileRows_unit hF₀ hrows)
  · have : (unitScale F₀ * A) ^ 2 = unitScale F₀ ^ 2 * A ^ 2 := by ring
    rw [this]
    have h2 : unitScale F₀ ^ 2 * (A ^ 2 - a * F₀) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linear_combination h2 + a * hl
  · intro r
    rw [cubic_unit hF₀, mul_eq_zero, or_iff_right (by positivity)]
    exact hroots r
  · rw [closureIntegral_unit, hcl, mul_zero]

end QS.JoinShear
