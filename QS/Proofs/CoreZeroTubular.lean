module

public import QS.Proofs.CoreZeroTraceError
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankHessian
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

/-! Uniform constants obtained by compactness of the core. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {W : Set E3} {x : E3}

theorem flat_size (b : Background) (x : E3) (hx : x ∈ b.Γ) : size b.Ψ x = 0 := by
  have hu := b.fill.axis.1 hx
  have hr := b.rank x hx
  unfold primitiveRank at hr
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr
  have e : fderiv ℝ (fderiv ℝ b.Ψ) x = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : primitiveHessian b.Ψ x v = 0 := by
      have h := congrArg (fun f => f v) hr
      simpa using h
    rw [PrimitiveRank.hessian_eq_zero_iff
      (PrimitiveRank.primitive_gradient_differentiableAt b.fill b.core hu)
      (PrimitiveRank.primitive_fderiv_differentiableAt b.fill b.core hu)] at hv
    rw [hv, zero_apply]
  rw [size, b.core.critical _ hx, norm_zero,zero_add]
  have h (M : E3 →L[ℝ] E3 →L[ℝ] ℝ) (h : M = 0) : ‖M‖ = 0 := by
    rw [h]
    exact @norm_zero (E3 →L[ℝ] E3 →L[ℝ] ℝ) _
  exact h _ e

theorem core_X (hx : x ∈ b.Γ) : 0 < ‖fderiv ℝ b.X x‖ := by
  have e := b.core.axial
  rw [dx_eq (b.fill.axis.1 hx),norm_smul,← PrimitiveRank.norm_gradient_eq,
    e.gradient_eq x hx,norm_smul,e.strength_eq x hx,Real.norm_eq_abs,Real.norm_eq_abs]
  have p := e.positive
  have k := b.core.curvature_pos x hx
  rw [abs_neg,abs_inv,abs_of_pos (pow_pos p 2),abs_of_pos (by positivity : 0 < 2 * b.F₀)]
  positivity

theorem around_bound (b : Background) {f : E3 → ℝ} (h : ∀ x ∈ b.Γ, ContinuousAt f x) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ x in 𝓝ˢ b.Γ, f x ≤ C := by
  obtain ⟨L,e⟩ := (PrimitiveRank.isCompact_core b.fill).exists_bound_of_continuousOn
    (f := f) (fun x hx => (h x hx).continuousWithinAt)
  filter_upwards [eventually_gt_atTop L] with C hC
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  have q := h x hx
  have le : f x < C := ((le_abs_self _).trans (e _ hx)).trans_lt hC
  exact (q.eventually (gt_mem_nhds le)).mono fun _ hm => le_of_lt hm

theorem around_small (b : Background) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x in 𝓝ˢ b.Γ, size b.Ψ x ≤ 1 ∧ 100 * C * size b.Ψ x ≤ 1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  have c := cont_size (b := b) (b.fill.axis.1 hx)
  have p : size b.Ψ x < 1 := by rw [b.flat_size _ hx]; norm_num
  have q : size b.Ψ x < 1 / (100 * C) := by rw [b.flat_size _ hx]; positivity
  filter_upwards [c.eventually (gt_mem_nhds p),c.eventually (gt_mem_nhds q)] with y hy hy'
  exact ⟨le_of_lt hy, by rw [mul_comm]; exact ((lt_div_iff₀ (by positivity)).mp hy').le⟩

theorem pair_cont (hx : x ∈ b.U) : ContinuousAt b.pairFn x :=
  (contDiffOn_angularPairing b.fill.equilibrium.field_smooth
    b.core.extended.action.generator_smooth).continuousOn.continuousAt
      (b.fill.equilibrium.isOpen.mem_nhds hx)

theorem factor_cont (hw : b.Ready W) (hx : x ∈ b.Γ) (C D : ℝ) :
    ContinuousAt (b.traceFactor C D) x := by
  have op := b.fill.equilibrium.isOpen
  have eq := b.fill.equilibrium
  have hu := b.fill.axis.1 hx
  have ha := pair_cont (b := b) hu
  have p : 0 < b.pairFn x := (hw.within (hw.around hx)).2
  have hb := (eq.field_smooth.continuousOn.continuousAt (op.mem_nhds hu)).norm
  have hp := cont_normD op eq.pressure_smooth hu
  have f := (smooth_invF b.fill).continuousOn.continuousAt (op.mem_nhds hu)
  exact (((ha.mul continuousAt_const).add (f.abs.mul hp)).add
    ((continuousAt_const.mul (ha.inv₀ p.ne')).mul hb)).add
      ((continuousAt_const.mul hb).mul continuousAt_const)

end

end QS.CoreZero.Background
