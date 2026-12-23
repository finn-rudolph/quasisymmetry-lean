module

public import QS.Proofs.CoreZeroSlots
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Proofs.PrimitiveRankProjection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A phase change only costs a smooth multiplier in the first two derivatives of the primitive. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


open ContinuousLinearMap
open Background

def cost (f : E3 → E3) (x : E3) :=
  ‖fderiv ℝ f x‖ + ‖fderiv ℝ (fderiv ℝ f) x‖ + ‖fderiv ℝ f x‖ ^ 2

theorem size_nonneg (Ψ : E3 → ℝ) (x : E3) : 0 ≤ size Ψ x :=
  add_nonneg (norm_nonneg _) (norm_nonneg (fderiv ℝ (fderiv ℝ Ψ) x))

theorem compare_size {Ψ : E3 → ℝ} {f : E3 → E3} {x : E3}
    (a : ContDiffAt ℝ ∞ Ψ (f x)) (b : ContDiffAt ℝ ∞ f x) (e : Ψ =ᶠ[𝓝 x] Ψ ∘ f)
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Ψ (f y) ∧ DifferentiableAt ℝ f y) :
    size Ψ x ≤ cost f x * size Ψ (f x) := by
  have d := b.differentiableAt (by simp)
  have a' := (a.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have b' := (b.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have p : fderiv ℝ Ψ =ᶠ[𝓝 x] fun y => (fderiv ℝ Ψ (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [e.eventuallyEq_nhds,h] with y hy hd
    rw [hy.fderiv_eq,fderiv_comp y hd.1 hd.2]
  let M := compL ℝ E3 E3 ℝ
  have l (u : E3 →L[ℝ] ℝ) : ‖M u‖ ≤ ‖u‖ :=
    (M u).opNorm_le_bound (norm_nonneg _) fun v => u.opNorm_comp_le v
  have r (v : E3 →L[ℝ] E3) : ‖M.flip v‖ ≤ ‖v‖ :=
    (M.flip v).opNorm_le_bound (norm_nonneg _) fun u =>
      (u.opNorm_comp_le v).trans_eq (mul_comm _ _)
  have θ : DifferentiableAt ℝ (fderiv ℝ Ψ ∘ f) x := a'.comp x d
  have eq := p.fderiv_eq (𝕜 := ℝ)
  have eq' := eq.trans (fderiv_clm_comp θ b')
  have pa : fderiv ℝ (fun y => fderiv ℝ Ψ (f y)) x = _ :=
    fderiv_comp x a' d
  rw [pa] at eq'
  let R := fderiv ℝ Ψ (f x)
  let X := fderiv ℝ f x
  let A := fderiv ℝ (fderiv ℝ Ψ) (f x)
  let B := fderiv ℝ (fderiv ℝ f) x
  have ha : ‖fderiv ℝ (fderiv ℝ Ψ) x‖ ≤ ‖R‖*‖B‖ + ‖X‖*(‖A‖*‖X‖) := by
    rw [eq']
    refine (norm_add_le ((M R).comp B) ((M.flip X).comp (A.comp X))).trans ?_
    exact add_le_add ((opNorm_comp_le (M R) B).trans
      (mul_le_mul_of_nonneg_right (l R) (norm_nonneg _)))
      ((opNorm_comp_le (M.flip X) (A.comp X)).trans
        (mul_le_mul (r X) (A.opNorm_comp_le X) (norm_nonneg _) (norm_nonneg _)))
  unfold size cost
  rw [p.eq_of_nhds]
  refine (add_le_add (R.opNorm_comp_le X) ha).trans ?_
  change ‖R‖ * ‖X‖ + (‖R‖*‖B‖ + ‖X‖*(‖A‖*‖X‖)) ≤ (‖X‖+‖B‖+‖X‖^2)*(‖R‖+‖A‖)
  linarith [mul_nonneg (norm_nonneg X) (norm_nonneg A),
    mul_nonneg (norm_nonneg B) (norm_nonneg A),mul_nonneg (sq_nonneg ‖X‖) (norm_nonneg R)]

end

end QS.CoreZero.Cylinder
