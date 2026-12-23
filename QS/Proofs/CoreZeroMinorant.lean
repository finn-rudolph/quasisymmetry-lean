module

public import QS.Proofs.CoreZeroHalfSpace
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

/-! A pointwise quadratic minorant for the primitive Hessian. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {t v a A σ : ℝ} {i : Bool} {x : E3}

theorem second_gap (hx : x ∈ b.face i v) (a σ : ℝ) (w : E3) :
    hess (b.gap i v a σ) x w w = σ * hess b.Ψ x w w -
      (b.grad i v * hess (b.side i) x w w + a * (fderiv ℝ (b.side i) x w)^2) := by
  let L := fun y => b.polySlope i v a (b.side i y)
  have eq : (fun y => fderiv ℝ (b.gap i v a σ) y w) =ᶠ[𝓝 x]
      fun y => σ * fderiv ℝ b.Ψ y w - L y * fderiv ℝ (b.side i) y w := by
    filter_upwards [b.fill.equilibrium.isOpen.eventually_mem hx.1.1.1] with y hy
    rw [gap_der hy,sub_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  have ho := b.fill.equilibrium.isOpen.mem_nhds hx.1.1.1
  have sf := b.core.extended.primitive.smooth.contDiffAt ho
  have sg := (b.smooth_side i).contDiffAt ho
  have h := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) w
  have dg := (sg.differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt L (a • fderiv ℝ (b.side i) x) x := by
    have e := (((dg.const_sub (b.radius i v)).const_mul a).const_sub (b.grad i v))
    simpa only [smul_neg,neg_neg] using! e
  have k : L x = b.grad i v := by unfold L polySlope; rw [hx.2,sub_self,mul_zero,sub_zero]
  have dl : DifferentiableAt ℝ (fun y => L y * fderiv ℝ (b.side i) y w) x :=
    hd.differentiableAt.mul (diff_slot sg w)
  rw [der_slot ((b.smooth_gap i v a σ).contDiffAt ho),
    fderiv_fun_sub ((diff_slot sf w).const_mul σ) dl,
    fderiv_const_mul (diff_slot sf w), fderiv_fun_mul hd.differentiableAt (diff_slot sg w),
    sub_apply,add_apply,hd.fderiv,k] at h
  simp only [smul_apply,smul_eq_mul,der_slot sf,der_slot sg] at h
  rw [h]
  ring

theorem Disk.minorant (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t)
    (hx : x ∈ b.slow i v) (h : b.Below i v A) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ w : E3,
      b.steepness x * hess (b.side i) x w w + A * (fderiv ℝ (b.side i) x w)^2 ≤
        σ * hess b.Ψ x w w := by
  obtain ⟨σ,hs,he⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * b.a v = |b.a v| := by
    rcases le_total 0 (b.a v) with l | l
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg l]⟩
    exact ⟨-1, by simp,by rw [neg_one_mul,abs_of_nonpos l]⟩
  refine ⟨σ,hs,fun w => ?_⟩
  have lim : Tendsto
      (fun a => b.grad i v * hess (b.side i) x w w + a * (fderiv ℝ (b.side i) x w)^2)
      (𝓝[<] A) (𝓝 (b.grad i v * hess (b.side i) x w w + A * (fderiv ℝ (b.side i) x w)^2)) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
  rw [(d.slow_grad hl hx).2]
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨u,hu⟩ := d.compare hv hl h ha
  have near := d.touches hl hu hx.1 hs
  have min := second_inward hx.1.1.1 (b.smooth_gap i v a σ)
    (d.flat_gap hv hl hx a he) (by rw [hx.1.1.2]; exact near) w
  rw [second_gap hx.1] at min
  exact sub_nonneg.mp min

end

end QS.CoreZero.Background
