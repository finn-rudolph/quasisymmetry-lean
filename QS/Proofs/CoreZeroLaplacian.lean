module

public import QS.Proofs.CoreZeroBarrier
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Proofs.PropagateFlat
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Trace of the primitive Hessian from force balance and the fitted generator. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


def pairFn := angularPairing b.B b.K

def traceFactor (C D : ℝ) (x : E3) := b.pairFn x * D + |invF b.B x| * ‖fderiv ℝ b.p x‖ +
  2 * (b.pairFn x)⁻¹ * ‖b.B x‖ + 6 * ‖b.B x‖ * C

variable {b} {W : Set E3} {x : E3} {C D : ℝ}

theorem curl_norm (Y : E3 → E3) (x : E3) : ‖curl Y x‖ ≤ 6 * ‖fderiv ℝ Y x‖ := by
  have k (j i) : |partialDeriv Y x j i| ≤ ‖fderiv ℝ Y x‖ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans (((fderiv ℝ Y x).le_opNorm (unit3 j)).trans_eq
      (by rw [unit3_norm,mul_one]))
  have h (i j) : |partialDeriv Y x i j - partialDeriv Y x j i| ≤ 2 * ‖fderiv ℝ Y x‖ :=
    (abs_sub _ _).trans ((add_le_add (k i j) (k j i)).trans_eq (by ring))
  rw [show 6 * ‖fderiv ℝ Y x‖ = 3 * (2 * ‖fderiv ℝ Y x‖) by ring]
  apply norm_coord_le
  intro i
  have hi : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hi i with rfl | rfl | rfl
  · rw [curl_apply_zero]; exact h _ _
  · rw [curl_apply_one]; exact h _ _
  rw [curl_apply_two]; exact h _ _

theorem curl_remainder (hx : x ∈ b.U) :
    curl (b.K - fit b.K x) x = curl b.K x - (2 : ℝ) • fitAxis b.K x := by
  apply E3.ext3 <;>
    simp [curl_apply_zero,curl_apply_one,curl_apply_two,partialDeriv,b.diff_fit x hx,
      crossLeftCLM_apply,cross_apply_zero,cross_apply_one,cross_apply_two] <;> ring

theorem axis_small (hw : b.Ready W) (hx : x ∈ W) :
    |inner ℝ (b.B x) (fitAxis b.K x)| ≤ (b.pairFn x)⁻¹ * ‖b.B x‖ * ‖fderiv ℝ b.Ψ x‖ := by
  have p : 0 < b.pairFn x := (hw.within hx).2
  have z := hw.fit x hx
  have e : inner ℝ (b.K x) (fitAxis b.K x) = 0 := by
    rw [z.velocity,rotationField,inner_cross_self_left]
  have h := abs_real_inner_le_norm (cross (b.B x) (gradient b.Ψ x)) (fitAxis b.K x)
  rw [z.unit,mul_one] at h
  have k := h.trans (PrimitiveRank.norm_cross_le _ _)
  conv_lhs at k =>
    rw [b.core.extended.primitive.gradient_eq x (hw.within hx).1,cross_cross_eq,
      inner_sub_left,real_inner_smul_left,real_inner_smul_left,e,mul_zero,sub_zero,abs_mul]
  rw [PrimitiveRank.norm_gradient_eq] at k
  change |b.pairFn x| * _ ≤ _ at k
  rw [abs_of_pos p] at k
  rw [mul_assoc,← div_eq_inv_mul]
  exact (le_div_iff₀ p).mpr (by rwa [mul_comm])

theorem trace_link (hx : x ∈ b.U) :
    traceD b.Ψ x - b.pairFn x * b.Jbar x =
    -(b.pairFn x * currentDefect b.B b.Φ x) -
      invF b.B x * inner ℝ (gradient b.Ψ x) (gradient b.p x) -
      inner ℝ (b.B x) (curl b.K x) := by
  have op := b.fill.equilibrium.isOpen
  have e : gradient b.Ψ =ᶠ[𝓝 x] fun y => cross (b.B y) (b.K y) :=
    (op.eventually_mem hx).mono (fun _ hy => b.core.extended.primitive.gradient_eq _ hy)
  rw [traceD,divergence_congr e,divergence_cross (b.fill.equilibrium.differentiableAt_field hx)
    (dif op b.core.extended.action.generator_smooth hx), b.fill.equilibrium.curl_eq hx,
    inner_add_right,real_inner_smul_right, real_inner_smul_right,← inner_cross_eq,
    cross_swap (b.K x),inner_neg_left,← b.core.extended.primitive.gradient_eq _ hx,
    real_inner_comm (b.B x) (b.K x)]
  unfold pairFn Jbar current currentDefect invF angularPairing
  ring

end

end QS.CoreZero.Background
