module

public import QS.Proofs.ZeroMomentCore
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Spatial jet tools for `ZeroHessianMoments`: smoothness of the field-line frame fields of
a smooth nonvanishing field, and constancy on the core from vanishing transport.

* `contDiffOn_fieldTangent`, `contDiffOn_fieldCurvature`, `contDiffOn_V`, `contDiffOn_Vlambda`:
  `T`, `D_T T`, `V = T × D_T T` and `Vλ` are smooth on the open solid.
* `contDiffAt_normalField`: `W = (D_T T)/|D_T T|²` is smooth where the curvature vector is
  nonzero.
* `contDiffOn_dir`, `differentiableAt_dir`: a derivative `X f` along a smooth field.
* `Setting.exists_const_of_transport`: `Bg = 0` on `Γ` makes `g` constant on `Γ`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff
open Set

variable {U Γ : Set E3} {B : E3 → E3} {p : E3 → ℝ}

/-- `X f` for smooth `f` and `X` is smooth. -/
theorem contDiffOn_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F}
    {X : E3 → E3} (hf : ContDiffOn ℝ ∞ f U) (hX : ContDiffOn ℝ ∞ X U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x (X x)) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply hX

/-- `X f` is differentiable where `f` is `C²` and `X` differentiable. -/
theorem differentiableAt_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F}
    {X : E3 → E3} {x : E3} (hf : ContDiffAt ℝ 2 f x) (hX : DifferentiableAt ℝ X x) :
    DifferentiableAt ℝ (fun z => fderiv ℝ f z (X z)) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply hX

theorem contDiffOn_fieldTangent (hE : IsEquilibrium U B p) :
    ContDiffOn ℝ ∞ (fieldTangent B) U := by
  show ContDiffOn ℝ ∞ (fun x => ‖B x‖⁻¹ • B x) U
  exact ((hE.field_smooth.norm ℝ hE.nonzero).inv fun x hx =>
    norm_ne_zero_iff.2 (hE.nonzero x hx)).smul hE.field_smooth

theorem contDiffOn_fieldCurvature (hE : IsEquilibrium U B p) :
    ContDiffOn ℝ ∞ (fieldCurvature B) U :=
  contDiffOn_dir (contDiffOn_fieldTangent hE) (contDiffOn_fieldTangent hE) hE.isOpen

theorem contDiffOn_V (hE : IsEquilibrium U B p) : ContDiffOn ℝ ∞ (Moments.V B) U :=
  contDiffOn_cross (contDiffOn_fieldTangent hE) (contDiffOn_fieldCurvature hE)

theorem contDiffOn_Vlambda (hE : IsEquilibrium U B p) : ContDiffOn ℝ ∞ (Moments.Vlambda B) U :=
  contDiffOn_dir hE.contDiffOn_parallelCurrentCoeff (contDiffOn_V hE) hE.isOpen

theorem contDiffAt_normalField (hE : IsEquilibrium U B p) {x : E3} (hx : x ∈ U)
    (h0 : fieldCurvature B x ≠ 0) : ContDiffAt ℝ ∞ (normalField B) x := by
  have hc : ContDiffAt ℝ ∞ (fieldCurvature B) x :=
    (contDiffOn_fieldCurvature hE).contDiffAt (hE.isOpen.mem_nhds hx)
  have hn : ContDiffAt ℝ ∞ (fun z => ‖fieldCurvature B z‖ ^ 2) x := hc.norm_sq ℝ
  have hpos : ‖fieldCurvature B x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  exact (hn.inv hpos).smul hc

namespace Setting

variable {s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
  {A₀ Ψ₀ σ : ℝ} (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
include H

theorem contDiffAt_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F}
    (hf : ContDiffOn ℝ ∞ f U) {x : E3} (hx : x ∈ Γ) : ContDiffAt ℝ 2 f x :=
  (hf.contDiffAt (H.equilibrium.isOpen.mem_nhds (H.subset hx))).of_le (by simp)

theorem differentiableAt_of_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} (hf : ContDiffOn ℝ ∞ f U) {x : E3} (hx : x ∈ Γ) : DifferentiableAt ℝ f x :=
  (H.contDiffAt_two hf hx).differentiableAt (by norm_num)

theorem fieldCurvature_ne {x : E3} (hx : x ∈ Γ) : fieldCurvature B x ≠ 0 :=
  norm_pos_iff.1 (H.core.curvature_pos x hx)

theorem differentiableAt_normalField {x : E3} (hx : x ∈ Γ) :
    DifferentiableAt ℝ (normalField B) x :=
  (contDiffAt_normalField H.equilibrium (H.subset hx) (H.fieldCurvature_ne hx)).differentiableAt
    (by simp)

/-- A function whose derivative along `B` vanishes on the core is constant there. -/
theorem exists_const_of_transport {g : E3 → ℝ} (hg : ∀ x ∈ Γ, DifferentiableAt ℝ g x)
    (hgB : ∀ x ∈ Γ, fderiv ℝ g x (B x) = 0) : ∃ c : ℝ, ∀ x ∈ Γ, g x = c := by
  obtain ⟨x₀, hx₀⟩ := H.nonempty
  exact ⟨g x₀, fun x hx =>
    Axial.eq_on_axis_of_fderiv_field_eq_zero H.filling.axis hg hgB x hx x₀ hx₀⟩

end Setting

end QS.ZeroMoment
