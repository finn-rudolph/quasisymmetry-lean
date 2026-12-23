module

public import QS.Proofs.CoreZeroTouch
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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

/-! Second-order condition using only the inward side of a regular level. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {x w : E3} {f : E3 → ℝ}

theorem diff_slot (hf : ContDiffAt ℝ ∞ f x) (w : E3) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y w) x :=
  ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const w)

theorem der_slot (hf : ContDiffAt ℝ ∞ f x) (v w : E3) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = hess f x v w := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1)
    (by simp)).differentiableAt (by simp)) (differentiableAt_const w)]
  simp [hess]

theorem ray_cont (x w : E3) : Tendsto (fun r : ℝ => x + r • w) (𝓝[>] 0) (𝓝 x) := by
  have k : Tendsto (fun r : ℝ => x + r • w) (𝓝 0) (𝓝 (x + (0 : ℝ) • w)) :=
    (line_der x w).continuousAt
  rw [zero_smul,add_zero] at k
  exact k.mono_left nhdsWithin_le_nhds

theorem second_ray (hx : x ∈ b.off) (hf : ContDiffOn ℝ ∞ f b.U) (hz : fderiv ℝ f x = 0)
    (hw : fderiv ℝ b.s x w < 0)
    (h : ∀ᶠ y in 𝓝 x, b.s y ≤ b.s x → f x ≤ f y) : 0 ≤ hess f x w w := by
  by_contra! neg
  let g := fun y => fderiv ℝ f y w
  let z := fun r : ℝ => x + r • w
  have op := b.fill.equilibrium.isOpen
  have c := hf.contDiffAt (op.mem_nhds hx.1)
  have dg : fderiv ℝ g x w < 0 := by unfold g; rwa [der_slot c]
  have m : ∀ᶠ r in 𝓝[>] (0 : ℝ), z r ∈ b.U ∧ g (z r) < 0 ∧ f x ≤ f (z r) := by
    filter_upwards [(ray_cont x w).eventually (op.eventually_mem hx.1),
      ray_lt (diff_slot c w) dg,ray_lt (dif b.off_open b.fill.label.smooth hx) hw,
      (ray_cont x w).eventually h] with r hr h1 h2 h3
    exact ⟨hr, by simpa only [z,g,hz,zero_apply] using h1,h3 h2.le⟩
  obtain ⟨u,hu,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp m
  obtain ⟨v,hv,hv'⟩ := exists_between hu
  have d (r) (hr : r ∈ Icc 0 v) : HasDerivAt (f ∘ z) (g (z r)) r := by
    have hor : z r ∈ b.U := by
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa [z] using hx.1
      exact (sub ⟨h0,hr.2.trans_lt hv'⟩).1
    have dz : HasDerivAt z w r := by
      simpa [z] using ((hasDerivAt_id' r).smul_const w).const_add x
    exact (dif op hf hor).hasFDerivAt.comp_hasDerivAt r dz
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope (f ∘ z) (g ∘ z) hv
    (fun r hr => (d r hr).continuousAt.continuousWithinAt)
    (fun r hr => d r (Ioo_subset_Icc_self hr))
  have bad : g (z r) < 0 := (sub ⟨hr.1,hr.2.trans hv'⟩).2.1
  apply bad.not_ge
  change 0 ≤ (g ∘ z) r
  rw [e]
  simpa only [Function.comp_apply,z,zero_smul,add_zero,sub_zero] using
    div_nonneg (sub_nonneg.mpr (sub ⟨hv,hv'⟩).2.2) hv.le

theorem second_inward (hx : x ∈ b.off) (hf : ContDiffOn ℝ ∞ f b.U) (hz : fderiv ℝ f x = 0)
    (h : ∀ᶠ y in 𝓝 x, b.s y ≤ b.s x → f x ≤ f y) (w : E3) : 0 ≤ hess f x w w := by
  have le (y) (hy : fderiv ℝ b.s x y ≤ 0) : 0 ≤ hess f x y y := by
    obtain ⟨z,he⟩ := ds_unit hx
    have t := ray_cont y (-z)
    have c : Continuous (fun w => hess f x w w) :=
      (fderiv ℝ (fderiv ℝ f) x).continuous.clm_apply continuous_id'
    have lim := (c.tendsto y).comp t
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with r hr
    apply second_ray hx hf hz _ h
    rw [map_add,map_smul,map_neg,smul_eq_mul,he]
    linarith [show 0 < r from hr]
  rcases le_total (fderiv ℝ b.s x w) 0 with a | a
  · exact le _ a
  simpa only [hess,map_neg,neg_apply,neg_neg] using le (-w) (by rw [map_neg]; linarith)

end

end QS.CoreZero.Background
