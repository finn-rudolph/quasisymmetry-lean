module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Taylor series of smooth data at a real center

For `f : ℝ → 𝕜` with `𝕜 = ℝ` or `ℂ` (any `RCLike` field) and a real center `s₀`,
`taylorSeries f s₀ : 𝕜⟦X⟧` has coefficients `f⁽ⁿ⁾(s₀)/n!`. The formal derivative `d⁄dX`
corresponds to `deriv` with no hypothesis at all (`taylorSeries_deriv`). Under
`ContDiffAt ℝ ∞ f s₀` the map respects sums, products, constants, powers, reciprocals of
functions nonzero at `s₀`, coercion `ℝ → ℂ` and complex conjugation, and depends only on the
germ at `s₀`.

All ring identities are proved by one induction on the coefficient index: the coefficient
`n + 1` of a Taylor series is the coefficient `n` of the Taylor series of the derivative,
divided by `n + 1`. The map is not injective on smooth germs (flat functions), so a formal
identity says nothing away from `s₀`; the zeroth coefficient gives the value at `s₀`
(`constantCoeff_taylorSeries`).
-/

@[expose] public section

namespace QS.TaylorField

open PowerSeries Filter Topology
open scoped ContDiff

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The Taylor series at the real center `s₀` of `f : ℝ → 𝕜`: coefficients `f⁽ⁿ⁾(s₀)/n!`. -/
noncomputable def taylorSeries (f : ℝ → 𝕜) (s₀ : ℝ) : 𝕜⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n f s₀ / (n.factorial : 𝕜)

variable {f g : ℝ → 𝕜} {s₀ : ℝ}

@[simp]
theorem coeff_taylorSeries (f : ℝ → 𝕜) (s₀ : ℝ) (n : ℕ) :
    coeff n (taylorSeries f s₀) = iteratedDeriv n f s₀ / (n.factorial : 𝕜) :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_taylorSeries (f : ℝ → 𝕜) (s₀ : ℝ) :
    constantCoeff (taylorSeries f s₀) = f s₀ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries]
  simp

private theorem factorial_ne_zero' (n : ℕ) : (n.factorial : 𝕜) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private theorem succ_ne_zero' (n : ℕ) : ((n : 𝕜) + 1) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

/-- The formal derivative of a Taylor series is the Taylor series of the derivative. No
hypothesis on `f` is needed. -/
theorem taylorSeries_deriv (f : ℝ → 𝕜) (s₀ : ℝ) :
    taylorSeries (deriv f) s₀ = d⁄dX (taylorSeries f s₀) := by
  ext n
  rw [coeff_derivative, coeff_taylorSeries, coeff_taylorSeries, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  have h1 := factorial_ne_zero' (𝕜 := 𝕜) n
  have h2 := succ_ne_zero' (𝕜 := 𝕜) n
  push_cast
  field_simp

/-- A coefficient of a power series over `𝕜` from the coefficient below of its derivative. -/
theorem coeff_succ_eq (A : 𝕜⟦X⟧) (n : ℕ) :
    coeff (n + 1) A = coeff n (d⁄dX A) / ((n : 𝕜) + 1) := by
  rw [coeff_derivative]
  field_simp [succ_ne_zero' (𝕜 := 𝕜) n]

theorem coeff_succ_taylorSeries (f : ℝ → 𝕜) (s₀ : ℝ) (n : ℕ) :
    coeff (n + 1) (taylorSeries f s₀) = coeff n (taylorSeries (deriv f) s₀) / ((n : 𝕜) + 1) := by
  rw [taylorSeries_deriv, coeff_succ_eq]

/-- The Taylor series depends only on the germ at `s₀`. -/
theorem taylorSeries_congr (h : f =ᶠ[𝓝 s₀] g) : taylorSeries f s₀ = taylorSeries g s₀ := by
  ext n
  simp only [coeff_taylorSeries, (h.iteratedDeriv n).eq_of_nhds]

@[simp]
theorem taylorSeries_const (c : 𝕜) (s₀ : ℝ) : taylorSeries (fun _ => c) s₀ = C c := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem taylorSeries_zero (s₀ : ℝ) : taylorSeries (fun _ => (0 : 𝕜)) s₀ = 0 := by
  simp

theorem taylorSeries_one (s₀ : ℝ) : taylorSeries (fun _ => (1 : 𝕜)) s₀ = 1 := by
  simp

/-! ### Smoothness near the center -/

theorem contDiffAt_deriv (hf : ContDiffAt ℝ ∞ f s₀) : ContDiffAt ℝ ∞ (deriv f) s₀ := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  exact h.clm_apply contDiffAt_const

theorem contDiffAt_of_infty (hf : ContDiffAt ℝ ∞ f s₀) (n : ℕ) : ContDiffAt ℝ n f s₀ :=
  hf.of_le (by exact_mod_cast le_top)

theorem eventually_differentiableAt (hf : ContDiffAt ℝ ∞ f s₀) :
    ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ f s :=
  ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun _ hs =>
    hs.differentiableAt one_ne_zero

/-! ### Ring operations -/

theorem taylorSeries_add (hf : ContDiffAt ℝ ∞ f s₀) (hg : ContDiffAt ℝ ∞ g s₀) :
    taylorSeries (fun s => f s + g s) s₀ = taylorSeries f s₀ + taylorSeries g s₀ := by
  ext n
  simp only [coeff_taylorSeries, map_add,
    iteratedDeriv_fun_add (contDiffAt_of_infty hf n) (contDiffAt_of_infty hg n), add_div]

theorem taylorSeries_neg (f : ℝ → 𝕜) (s₀ : ℝ) :
    taylorSeries (fun s => -f s) s₀ = -taylorSeries f s₀ := by
  ext n
  simp only [coeff_taylorSeries, map_neg, iteratedDeriv_fun_neg, neg_div]

theorem taylorSeries_sub (hf : ContDiffAt ℝ ∞ f s₀) (hg : ContDiffAt ℝ ∞ g s₀) :
    taylorSeries (fun s => f s - g s) s₀ = taylorSeries f s₀ - taylorSeries g s₀ := by
  ext n
  simp only [coeff_taylorSeries, map_sub,
    iteratedDeriv_fun_sub (contDiffAt_of_infty hf n) (contDiffAt_of_infty hg n), sub_div]

theorem taylorSeries_const_mul (c : 𝕜) (f : ℝ → 𝕜) (s₀ : ℝ) :
    taylorSeries (fun s => c * f s) s₀ = C c * taylorSeries f s₀ := by
  ext n
  simp only [coeff_taylorSeries, coeff_C_mul, iteratedDeriv_const_mul_field, mul_div_assoc]

theorem taylorSeries_div_const (f : ℝ → 𝕜) (c : 𝕜) (s₀ : ℝ) :
    taylorSeries (fun s => f s / c) s₀ = taylorSeries f s₀ * C c⁻¹ := by
  ext n
  simp only [coeff_taylorSeries, coeff_mul_C, iteratedDeriv_div_const]
  ring

/-- The product rule, by induction on the coefficient index. -/
theorem taylorSeries_mul (hf : ContDiffAt ℝ ∞ f s₀) (hg : ContDiffAt ℝ ∞ g s₀) :
    taylorSeries (fun s => f s * g s) s₀ = taylorSeries f s₀ * taylorSeries g s₀ := by
  ext n
  induction n generalizing f g with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_taylorSeries]
  | succ n ih =>
    have hd : deriv (fun s => f s * g s) =ᶠ[𝓝 s₀] fun s => deriv f s * g s + f s * deriv g s := by
      filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with s h1 h2
      exact deriv_fun_mul h1 h2
    have hf' := contDiffAt_deriv hf
    have hg' := contDiffAt_deriv hg
    have hl : d⁄dX (taylorSeries f s₀ * taylorSeries g s₀) =
        d⁄dX (taylorSeries f s₀) * taylorSeries g s₀ + taylorSeries f s₀ * d⁄dX (taylorSeries g s₀) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [coeff_succ_taylorSeries, taylorSeries_congr hd, taylorSeries_add (hf'.mul hg) (hf.mul hg'),
      map_add, ih hf' hg, ih hf hg', coeff_succ_eq (taylorSeries f s₀ * taylorSeries g s₀), hl,
      map_add, ← taylorSeries_deriv, ← taylorSeries_deriv]

theorem taylorSeries_pow (hf : ContDiffAt ℝ ∞ f s₀) (k : ℕ) :
    taylorSeries (fun s => f s ^ k) s₀ = taylorSeries f s₀ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    rw [taylorSeries_mul (hf.pow k) hf, ih]

/-- Reciprocal of a function nonzero at the center. -/
theorem taylorSeries_inv (hf : ContDiffAt ℝ ∞ f s₀) (h0 : f s₀ ≠ 0) :
    taylorSeries (fun s => (f s)⁻¹) s₀ = (taylorSeries f s₀)⁻¹ := by
  have hne : ∀ᶠ s in 𝓝 s₀, f s ≠ 0 := hf.continuousAt.eventually_ne h0
  have hone : (fun s => f s * (f s)⁻¹) =ᶠ[𝓝 s₀] fun _ => (1 : 𝕜) := by
    filter_upwards [hne] with s hs
    exact mul_inv_cancel₀ hs
  have hi : ContDiffAt ℝ ∞ (fun s => (f s)⁻¹) s₀ := hf.inv h0
  have hprod := taylorSeries_mul hf hi
  rw [taylorSeries_congr hone, taylorSeries_one] at hprod
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simpa using h0), mul_comm]
  exact hprod.symm

theorem taylorSeries_div (hf : ContDiffAt ℝ ∞ f s₀) (hg : ContDiffAt ℝ ∞ g s₀) (h0 : g s₀ ≠ 0) :
    taylorSeries (fun s => f s / g s) s₀ = taylorSeries f s₀ * (taylorSeries g s₀)⁻¹ := by
  have hi : ContDiffAt ℝ ∞ (fun s => (g s)⁻¹) s₀ := hg.inv h0
  simp only [div_eq_mul_inv]
  rw [taylorSeries_mul hf hi, taylorSeries_inv hg h0]

/-! ### Values and nonvanishing at the center -/

theorem taylorSeries_ne_zero (h : f s₀ ≠ 0) : taylorSeries f s₀ ≠ 0 := by
  intro h'
  apply h
  rw [← constantCoeff_taylorSeries f s₀, h', map_zero]

/-- The value at the center of a function with vanishing formal Taylor series. -/
theorem eq_zero_of_taylorSeries_eq_zero (h : taylorSeries f s₀ = 0) : f s₀ = 0 := by
  rw [← constantCoeff_taylorSeries f s₀, h, map_zero]

/-! ### Coercion from ℝ and complex conjugation -/

/-- Real Taylor series pushed to `ℂ⟦X⟧` are the Taylor series of the complexified function. -/
theorem taylorSeries_ofReal {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f s₀) :
    taylorSeries (fun s => (f s : ℂ)) s₀ = PowerSeries.map Complex.ofRealHom (taylorSeries f s₀) := by
  ext n
  induction n generalizing f with
  | zero =>
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_taylorSeries, constantCoeff_taylorSeries]
    rfl
  | succ n ih =>
    have hd : deriv (fun s => (f s : ℂ)) =ᶠ[𝓝 s₀] fun s => ((deriv f s : ℝ) : ℂ) := by
      filter_upwards [eventually_differentiableAt hf] with s hs
      exact hs.hasDerivAt.ofReal_comp.deriv
    rw [coeff_succ_taylorSeries, taylorSeries_congr hd, ih (contDiffAt_deriv hf), coeff_map,
      coeff_map, coeff_succ_taylorSeries, map_div₀]
    simp

/-- Conjugation acts coefficientwise. -/
theorem taylorSeries_conj (hf : ContDiffAt ℝ ∞ f s₀) :
    taylorSeries (fun s => starRingEnd 𝕜 (f s)) s₀ =
      PowerSeries.map (starRingEnd 𝕜) (taylorSeries f s₀) := by
  ext n
  induction n generalizing f with
  | zero =>
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_taylorSeries, constantCoeff_taylorSeries]
  | succ n ih =>
    have hd : deriv (fun s => starRingEnd 𝕜 (f s)) =ᶠ[𝓝 s₀]
        fun s => starRingEnd 𝕜 (deriv f s) := by
      filter_upwards [eventually_differentiableAt hf] with s hs
      exact hs.hasDerivAt.star.deriv
    rw [coeff_succ_taylorSeries, taylorSeries_congr hd, ih (contDiffAt_deriv hf), coeff_map,
      coeff_map, coeff_succ_taylorSeries, map_div₀]
    simp

end QS.TaylorField
