module

public import QS.Lib.TaylorFieldSeries
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# From a formal identity at one center to the whole arc

A formal identity at a real center `s₀` holds for the germ at `s₀` only when the function is
determined by its Taylor series. This file isolates exactly what passes from formal identities
to an arc.

* One center suffices for real-analytic data on a connected arc (`taylorSeries_eq_zero_iff`,
  `eqOn_zero_of_taylorSeries_eq_zero`: Mathlib's analytic order and identity theorem).
* Polynomial expressions of smooth (resp. analytic) data have as Taylor series the polynomial
  evaluated at the Taylor series (`taylorSeries_eval`; analyticity: `analyticAt_eval`).
-/

@[expose] public section

namespace QS.TaylorField

open PowerSeries Filter Topology
open scoped ContDiff

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {s₀ : ℝ}

/-- For a function analytic at `s₀`, the Taylor series vanishes iff the germ vanishes. -/
theorem taylorSeries_eq_zero_iff (hf : AnalyticAt ℝ f s₀) :
    taylorSeries f s₀ = 0 ↔ ∀ᶠ s in 𝓝 s₀, f s = 0 := by
  rw [← analyticOrderAt_eq_top, ENat.eq_top_iff_forall_ge]
  constructor
  · intro h n
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
    intro i _
    have h' := congrArg (coeff i) h
    rw [coeff_taylorSeries, map_zero, div_eq_zero_iff] at h'
    exact h'.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
  · intro h
    ext n
    rw [coeff_taylorSeries, map_zero]
    have h' := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf (n := n + 1)).mp (h _) n
      (Nat.lt_succ_self n)
    rw [h', zero_div]

/-- Identity theorem: real-analytic data on a connected set whose Taylor series vanishes at one
center vanish on the whole set. -/
theorem eqOn_zero_of_taylorSeries_eq_zero {U : Set ℝ} (hf : AnalyticOnNhd ℝ f U)
    (hU : IsPreconnected U) (h₀ : s₀ ∈ U) (h : taylorSeries f s₀ = 0) : Set.EqOn f 0 U :=
  hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h₀
    ((taylorSeries_eq_zero_iff (hf s₀ h₀)).mp h)

/-! ### Polynomial expressions -/

variable {σ : Type*}

/-- The Taylor series of a polynomial expression in smooth functions is the polynomial evaluated
at their Taylor series. -/
theorem taylorSeries_eval (q : MvPolynomial σ 𝕜) {F : σ → ℝ → 𝕜}
    (hF : ∀ i, ContDiffAt ℝ ∞ (F i) s₀) :
    taylorSeries (fun s => MvPolynomial.eval (fun i => F i s) q) s₀ =
      MvPolynomial.eval₂ C (fun i => taylorSeries (F i) s₀) q := by
  suffices h : ContDiffAt ℝ ∞ (fun s => MvPolynomial.eval (fun i => F i s) q) s₀ ∧
      taylorSeries (fun s => MvPolynomial.eval (fun i => F i s) q) s₀ =
        MvPolynomial.eval₂ C (fun i => taylorSeries (F i) s₀) q from h.2
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.eval₂_C, taylorSeries_const]
    exact ⟨contDiffAt_const, trivial⟩
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add]
    exact ⟨hp.1.add hq.1, by rw [taylorSeries_add hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact ⟨hp.1.mul (hF n), by rw [taylorSeries_mul hp.1 (hF n), hp.2]⟩

/-- Polynomial expressions of analytic functions are analytic. -/
theorem analyticAt_eval (q : MvPolynomial σ 𝕜) {F : σ → ℝ → 𝕜} (hF : ∀ i, AnalyticAt ℝ (F i) s₀) :
    AnalyticAt ℝ (fun s => MvPolynomial.eval (fun i => F i s) q) s₀ := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hF n)

end QS.TaylorField
