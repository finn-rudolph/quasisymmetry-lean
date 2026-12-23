module

public import QS.Proofs.CoreZeroLaplacian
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
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform pointwise estimate for the trace residual before shrinking the solid. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {W : Set E3} {x : E3} {C D : ℝ}

theorem curl_generator (hw : b.Ready W) (hx : x ∈ W)
    (hk : ‖fderiv ℝ (b.K - fit b.K x) x‖ ≤ C * size b.Ψ x ^ 2) :
    |inner ℝ (b.B x) (curl b.K x)| ≤
      (2 * (b.pairFn x)⁻¹ * ‖b.B x‖) * ‖fderiv ℝ b.Ψ x‖ +
      6 * ‖b.B x‖ * C * size b.Ψ x ^ 2 := by
  have e := (abs_real_inner_le_norm (b.B x) (curl (b.K - fit b.K x) x)).trans
    (mul_le_mul_of_nonneg_left ((curl_norm _ _).trans (mul_le_mul_of_nonneg_left hk
      (by norm_num : (0 : ℝ) ≤ 6))) (norm_nonneg _))
  rw [curl_remainder (hw.within hx).1,inner_sub_right,real_inner_smul_right] at e
  have z := abs_sub_abs_le_abs_sub (inner ℝ (b.B x) (curl b.K x))
    (2 * inner ℝ (b.B x) (fitAxis b.K x))
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at z
  linarith only [z,e,axis_small hw hx]

theorem trace_error (hw : b.Ready W) (hx : x ∈ W)
    (hc : 0 < C) (hd : 0 < D)
    (hk : ‖fderiv ℝ (b.K - fit b.K x) x‖ ≤ C * size b.Ψ x ^ 2)
    (hj : |currentDefect b.B b.Φ x| ≤ D * ‖fderiv ℝ b.Ψ x‖) :
    |traceD b.Ψ x - b.pairFn x * b.Jbar x| ≤
      b.traceFactor C D x * (‖fderiv ℝ b.Ψ x‖ + size b.Ψ x ^ 2) := by
  have hp : 0 < b.pairFn x := (hw.within hx).2
  rw [trace_link (hw.within hx).1]
  have e := abs_real_inner_le_norm (gradient b.Ψ x) (gradient b.p x)
  rw [PrimitiveRank.norm_gradient_eq,PrimitiveRank.norm_gradient_eq] at e
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_sub _ _).trans le_rfl) (curl_generator hw hx hk)).trans
  rw [abs_neg,abs_mul,abs_of_pos hp,abs_mul]
  let A := b.pairFn x * D + |invF b.B x| * ‖fderiv ℝ b.p x‖ + 2 * (b.pairFn x)⁻¹ * ‖b.B x‖
  have z1 := mul_nonneg (show 0 ≤ A by unfold A; positivity) (sq_nonneg (size b.Ψ x))
  have z2 : 0 ≤ 6 * ‖b.B x‖ * C * ‖fderiv ℝ b.Ψ x‖ := by positivity
  unfold traceFactor
  unfold A at z1
  linarith only [mul_le_mul_of_nonneg_left hj hp.le,mul_le_mul_of_nonneg_left e
    (abs_nonneg (invF b.B x)), z1,z2]

theorem smoothed_error (hw : b.Ready W) (hs : b.SmallFit W) :
    ∃ V : Set E3, IsOpen V ∧ b.Γ ⊆ V ∧ V ⊆ W ∧ ∃ C D, ∀ x ∈ V,
      |traceD b.Ψ x - b.pairFn x * b.Jbar x| ≤
        b.traceFactor C D x * (‖fderiv ℝ b.Ψ x‖ + size b.Ψ x ^ 2) := by
  obtain ⟨V,op,inc,sub,C,hc,fit⟩ := hs
  obtain ⟨x,hx⟩ := b.core_pt
  obtain ⟨T,ot,bt,_,D,hd,hj⟩ := (hw.singular _ hx).1 0 1
  rw [b.core.orbit _ hx] at bt
  refine ⟨V ∩ T,op.inter ot,subset_inter inc bt,inter_subset_left.trans sub,C,D,fun y hy =>
    trace_error hw (sub hy.1) hc hd ?_ ?_⟩
  · have h := fit y hy.1 0 ⟨le_rfl,period_pos.le⟩ 1 (by decide)
    rwa [b.core.extended.action.zero _ (hw.within (sub hy.1)).1,norm_iteratedFDeriv_one] at h
  have h := hj _ hy.2
  rw [pow_one,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  exact (le_add_of_nonneg_right (norm_nonneg (iteratedFDeriv ℝ 0
    (defectPotential b.B b.Φ) y))).trans h

end

end QS.CoreZero.Background
