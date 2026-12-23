module

public import QS.Proofs.CoreZeroFaces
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

/-! The outward derivative at a support of a solid. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


def rate (x : E3) := ‖fderiv ℝ b.X x‖ / ‖fderiv ℝ b.s x‖
def steepness (x : E3) := ‖fderiv ℝ b.Ψ x‖ / ‖fderiv ℝ b.X x‖
def sensitivity (x : E3) := ‖fderiv ℝ b.Jbar x‖ / ‖fderiv ℝ b.X x‖
def slow (i : Bool) (v : ℝ) := {x ∈ b.face i v | IsMinOn b.rate (b.face i v) x}

variable {b} {t v : ℝ} {i : Bool} {x : E3}

theorem line_der (x w : E3) : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x

theorem ray_der {f : E3 → ℝ} (h : DifferentiableAt ℝ f x) (w : E3) :
    HasDerivAt (fun t : ℝ => f (x + t • w)) (fderiv ℝ f x w) 0 := by
  have e := (show DifferentiableAt ℝ f (x + (0 : ℝ) • w) by simpa).hasFDerivAt
  simpa only [zero_smul,add_zero] using! e.comp_hasDerivAt 0 (line_der x w)

theorem ray_lt {f : E3 → ℝ} (h : DifferentiableAt ℝ f x) {w : E3} (hw : fderiv ℝ f x w < 0) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), f (x + u • w) < f x := by
  filter_upwards [self_mem_nhdsWithin,
    (ray_der h w).tendsto_slope_zero_right.eventually (gt_mem_nhds hw)] with u hu he
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at he
  exact sub_neg.mp (neg_of_mul_neg_right he (inv_nonneg.mpr (le_of_lt hu)))

theorem ds_pos (hx : x ∈ b.off) : 0 < ‖fderiv ℝ b.s x‖ := by
  rw [← PrimitiveRank.norm_gradient_eq]
  exact norm_pos_iff.mpr (b.fill.label.regular _ hx)

theorem ds_unit (hx : x ∈ b.off) : ∃ w, fderiv ℝ b.s x w = 1 := by
  have h := PrimitiveRank.gradient_sq_ne b.fill hx
  exact ⟨(‖gradient b.s x‖^2)⁻¹ • gradient b.s x, by
    rw [map_smul, smul_eq_mul, PrimitiveRank.fderiv_gradient_self, inv_mul_cancel₀ h]⟩

theorem Disk.dx_pos (d : b.Disk t) (hx : x ∈ b.solid t) : 0 < ‖fderiv ℝ b.X x‖ :=
  norm_pos_iff.mpr (d.regular _ hx)

theorem Disk.rate_pos (d : b.Disk t) (hl : v ≤ t) (hx : x ∈ b.level v) : 0 < b.rate x :=
  div_pos (d.dx_pos (b.solid_inc hl (b.level_solid v hx))) (ds_pos hx.1)

theorem side_norm (b : Background) (i : Bool) (x : E3) :
    ‖fderiv ℝ (b.side i) x‖ = ‖fderiv ℝ b.X x‖ := by
  cases i
  · change ‖fderiv ℝ (-b.X) x‖ = _
    rw [fderiv_neg,norm_neg]
  rfl

theorem inward (hv : v ∈ b.I) (hx : x ∈ b.face i v)
    {w : E3} (hw : fderiv ℝ b.s x w < 0) : fderiv ℝ (b.side i) x w ≤ 0 := by
  have h := dif b.off_open b.fill.label.smooth hx.1.1
  have hm : IsMaxOn (b.side i) (b.solid v) x :=
    fun _ hy => (side_le hv i hy).trans_eq hx.2.symm
  apply hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (dif b.fill.equilibrium.isOpen (b.smooth_side i) hx.1.1.1).hasFDerivAt.hasFDerivWithinAt
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  have e : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 (x + (0 : ℝ) • w)) := (line_der x w).continuousAt
  simp only [zero_smul, add_zero] at e
  filter_upwards [ray_lt h hw,mem_nhdsWithin_of_mem_nhds
    (e (b.off_open.mem_nhds hx.1.1))] with u hs hu
  exact Or.inr ⟨hu, hs.le.trans_eq hx.1.2⟩

theorem side_rate (hv : v ∈ b.I) (hx : x ∈ b.face i v) :
    fderiv ℝ (b.side i) x = b.rate x • fderiv ℝ b.s x := by
  obtain ⟨w, hw⟩ := ds_unit hx.1.1
  let L := fderiv ℝ (b.side i) x
  let S := fderiv ℝ b.s x
  have sw : S w = 1 := hw
  have pos : 0 ≤ L w := by
    have h : L (-w) ≤ 0 := inward hv hx (by rw [map_neg, hw]; norm_num)
    rwa [map_neg, neg_nonpos] at h
  have le (y : E3) : L y ≤ L w * S y := by
    have he : Tendsto (fun r : ℝ => L (y - (S y + r) • w)) (𝓝[>] 0)
        (𝓝 (L (y - (S y + 0) • w))) := by
      exact (show Continuous (fun r : ℝ => L (y - (S y + r) • w)) from
        L.continuous.comp (continuous_const.sub ((continuous_const.add continuous_id').smul
          continuous_const))).continuousWithinAt
    have h : L (y - (S y + 0) • w) ≤ 0 := by
      apply le_of_tendsto he
      filter_upwards [self_mem_nhdsWithin] with r hr
      apply inward hv hx
      change S _ < 0
      rw [map_sub, map_smul, smul_eq_mul, sw]
      linarith [show 0 < r from hr]
    rw [add_zero,map_sub,map_smul,smul_eq_mul] at h
    linarith
  have e : L = L w • S := by
    ext y
    have k := le (-y)
    rw [map_neg,map_neg] at k
    rw [smul_apply, smul_eq_mul]
    exact le_antisymm (le y) (by linarith)
  have en := congrArg norm e
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg pos] at en
  have k : b.rate x = L w := by
    unfold rate
    rw [← b.side_norm i]
    exact (div_eq_iff (ds_pos hx.1.1).ne').mpr en
  rw [k]
  exact e

end

end QS.CoreZero.Background
