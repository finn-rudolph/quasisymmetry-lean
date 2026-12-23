module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Remove a purely imaginary transport coefficient before applying
Grönwall. The bound is uniform in the size of the phase. -/

public section

namespace QS.FrontierOrbit

open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]

theorem propagate {f v : ℝ → E} {a : ℝ → ℝ} {K B H s t : ℝ}
    (ha : Continuous a)
    (hf : ∀ x, HasDerivAt f ((Complex.I * (a x : ℂ)) • f x + v x) x)
    (hb : ∀ x, ‖v x‖ ≤ K * (‖f x‖ + B))
    (hK : 0 < K) (hB : 0 ≤ B) (hst : s ≤ t) (h : K * (t-s) ≤ H) :
    ‖f t‖ ≤ (‖f s‖ + B) * Real.exp H := by
  let g (x : ℝ) := ∫ y in (0:ℝ)..x, a y
  let e (x : ℝ) := Complex.exp (-(Complex.I * (g x : ℂ)))
  have he (x : ℝ) : ‖e x‖ = 1 := by simp [e,Complex.norm_exp,Complex.mul_re]
  have hn (x : ℝ) : ‖(e • f) x‖ = ‖f x‖ := by
    change ‖e x • f x‖ = _
    rw [norm_smul,he,one_mul]
  have hh (x : ℝ) : HasDerivAt (e • f) (e x • v x) x := by
    have hg : HasDerivAt g (a x) x := intervalIntegral.integral_hasDerivAt_right
      (ha.intervalIntegrable _ _) ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
    have hd : HasDerivAt e (e x * -(Complex.I * a x)) x :=
      ((hg.ofReal_comp.const_mul Complex.I).neg).cexp
    refine (hd.smul (hf x)).congr_deriv ?_
    rw [smul_add,smul_smul,mul_neg,neg_smul]
    abel
  have hc : Continuous (e • f) := continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  have H' := norm_le_gronwallBound_of_norm_deriv_right_le
    (f' := fun x => e x • v x) (a := s) (b := t) (K := K) (ε := K*B) hc.continuousOn
    (fun x _ => (hh x).hasDerivWithinAt) (hn s).le
    (fun x _ => by rw [norm_smul,he,one_mul,hn,← mul_add]; exact hb x) t ⟨hst,le_rfl⟩
  rw [hn,gronwallBound_of_K_ne_0 hK.ne',mul_div_cancel_left₀ _ hK.ne'] at H'
  refine H'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
    (add_nonneg (norm_nonneg _) hB)))
  linarith

end QS.FrontierOrbit
