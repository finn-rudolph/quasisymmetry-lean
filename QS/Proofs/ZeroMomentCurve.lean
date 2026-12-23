module

public import QS.Defs.PhysicalMoments
public import QS.Defs.Equilibrium
import QS.Lib.Vector3
import QS.Lib.MagneticTimeTaylor
import QS.Lib.SmoothFlowBasic
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Spatial jet tools along a magnetic parametrization of a unit-strength core. Nothing here uses the
rank or the moments.

For a one-turn magnetic parametrization `η` of `Γ` (`IsAxisParam`) of a smooth equilibrium with
`|B| = 1` on `Γ`:
* `IsAxisParam.contDiff`: `η` is smooth (bootstrap of `η' = B ∘ η`);
* `IsAxisParam.norm_deriv`: unit speed;
* `IsAxisParam.deriv_deriv`: `η'' = (DT T)(η)`, hence `k = |DT T|` and `N/k = (DT T)/|DT T|²`;
* smoothness and periodicity of `k`, `N`, `L`, `τ`;
* `IsAxisParam.exists_translate`: two such parametrizations differ by a translation of the
  parameter, and the Frenet data translate with them. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff
open Set

/-- `w = k²` along the curve. -/
@[expose] noncomputable def wf (η : ℝ → E3) : ℝ → ℝ := fun l => Frenet.curvature η l ^ 2

/-- `x = k'/k` along the curve. -/
@[expose] noncomputable def xf (η : ℝ → E3) : ℝ → ℝ :=
  fun l => deriv (Frenet.curvature η) l / Frenet.curvature η l

/-- `y = τ - λ₀/2` along the curve. -/
@[expose] noncomputable def yf (η : ℝ → E3) (lam : ℝ) : ℝ → ℝ := fun l => Frenet.torsion η l - lam / 2

/-- The field `W = N/k` written spatially, `(DT T)/|DT T|²`. -/
@[expose] noncomputable def normalField (B : E3 → E3) (x : E3) : E3 :=
  (‖fieldCurvature B x‖ ^ 2)⁻¹ • fieldCurvature B x

/-- A one-turn magnetic parametrization of `Γ`, as quantified in `ZeroHessianMoments`. -/
structure IsAxisParam (Γ : Set E3) (B : E3 → E3) (η : ℝ → E3) (P : ℝ) : Prop where
  curve : IsClosedCurve η P
  range : Set.range η = Γ
  velocity : ∀ l, deriv η l = B (η l)

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {P : ℝ}
    (hf : Function.Periodic f P) : Function.Periodic (deriv f) P := by
  intro l
  rw [← deriv_comp_add_const]
  congr 1
  funext t
  exact hf t

/-- The derivative of a translate. -/
theorem deriv_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F)
    (c : ℝ) : deriv (fun l => f (l + c)) = fun l => deriv f (l + c) :=
  funext fun l => deriv_comp_add_const f c l

variable {U Γ : Set E3} {B : E3 → E3} {p : E3 → ℝ} {η : ℝ → E3} {P : ℝ}

namespace IsAxisParam

theorem mem (hη : IsAxisParam Γ B η P) (l : ℝ) : η l ∈ Γ := by
  rw [← hη.range]
  exact ⟨l, rfl⟩

theorem hasDerivAt (hη : IsAxisParam Γ B η P) (l : ℝ) : HasDerivAt η (B (η l)) l := by
  rw [← hη.velocity]
  exact (hη.curve.contDiff.differentiable (by simp) l).hasDerivAt

/-- A magnetic trajectory inside the smooth region is smooth. -/
theorem contDiff (hE : IsEquilibrium U B p) (hΓ : Γ ⊆ U) (hη : IsAxisParam Γ B η P) :
    ContDiff ℝ ∞ η := by
  rw [← contDiffOn_univ]
  exact MagneticTime.contDiffOn_traj hE.field_smooth isOpen_univ
    (fun l _ => hΓ (hη.mem l)) (fun l _ => hη.hasDerivAt l)

theorem norm_field (hunit : ∀ x ∈ Γ, strengthSq B x = 1) {x : E3} (hx : x ∈ Γ) :
    ‖B x‖ = 1 := by
  have h := hunit x hx
  unfold strengthSq at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- Unit speed. -/
theorem norm_deriv (hunit : ∀ x ∈ Γ, strengthSq B x = 1) (hη : IsAxisParam Γ B η P) (l : ℝ) :
    ‖deriv η l‖ = 1 := by
  rw [hη.velocity]
  exact norm_field hunit (hη.mem l)

/-- On a unit-strength core the unit tangent is `B`. -/
theorem fieldTangent_eq (hunit : ∀ x ∈ Γ, strengthSq B x = 1) {x : E3} (hx : x ∈ Γ) :
    fieldTangent B x = B x := by
  unfold fieldTangent
  rw [norm_field hunit hx, inv_one, one_smul]

/-- The acceleration is the spatial curvature vector `DT T`. -/
theorem deriv_deriv (hE : IsEquilibrium U B p) (hΓ : Γ ⊆ U)
    (hunit : ∀ x ∈ Γ, strengthSq B x = 1) (hη : IsAxisParam Γ B η P) (l : ℝ) :
    deriv (deriv η) l = fieldCurvature B (η l) := by
  have hT : deriv η = fieldTangent B ∘ η := funext fun t => by
    rw [hη.velocity, Function.comp_apply, fieldTangent_eq hunit (hη.mem t)]
  have hx : η l ∈ U := hΓ (hη.mem l)
  have hdT : DifferentiableAt ℝ (fieldTangent B) (η l) :=
    Axial.differentiableAt_fieldTangent (hE.differentiableAt_field hx) (hE.nonzero _ hx)
  have h := hdT.hasFDerivAt.comp_hasDerivAt l (hη.hasDerivAt l)
  rw [hT, h.deriv]
  unfold fieldCurvature
  rw [fieldTangent_eq hunit (hη.mem l)]

theorem curvature_eq (hE : IsEquilibrium U B p) (hΓ : Γ ⊆ U)
    (hunit : ∀ x ∈ Γ, strengthSq B x = 1) (hη : IsAxisParam Γ B η P) (l : ℝ) :
    Frenet.curvature η l = ‖fieldCurvature B (η l)‖ := by
  unfold Frenet.curvature
  rw [hη.deriv_deriv hE hΓ hunit]

theorem W_eq (hE : IsEquilibrium U B p) (hΓ : Γ ⊆ U)
    (hunit : ∀ x ∈ Γ, strengthSq B x = 1) (hη : IsAxisParam Γ B η P) (l : ℝ) :
    Moments.W η l = normalField B (η l) := by
  unfold Moments.W Frenet.normal normalField
  rw [hη.curvature_eq hE hΓ hunit, hη.deriv_deriv hE hΓ hunit, smul_smul, ← mul_inv, ← sq]

end IsAxisParam

/-! ### Smoothness of the Frenet data of a smooth curve of positive curvature -/

section Smooth

variable (hs : ContDiff ℝ ∞ η) (hk : ∀ l, 0 < Frenet.curvature η l)
include hs

theorem contDiff_deriv : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.1 hs).2

theorem contDiff_deriv_deriv : ContDiff ℝ ∞ (deriv (deriv η)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_deriv hs)).2

include hk

theorem contDiff_curvature : ContDiff ℝ ∞ (Frenet.curvature η) :=
  (contDiff_deriv_deriv hs).norm ℝ fun l => norm_pos_iff.1 (hk l)

theorem contDiff_normal : ContDiff ℝ ∞ (Frenet.normal η) := by
  show ContDiff ℝ ∞ (fun l => (Frenet.curvature η l)⁻¹ • deriv (deriv η) l)
  exact ((contDiff_curvature hs hk).inv fun l => (hk l).ne').smul (contDiff_deriv_deriv hs)

theorem contDiff_binormal : ContDiff ℝ ∞ (Frenet.binormal η) := by
  show ContDiff ℝ ∞ (fun l => cross (deriv η l) (Frenet.normal η l))
  rw [← contDiffOn_univ]
  exact contDiffOn_cross (contDiff_deriv hs).contDiffOn (contDiff_normal hs hk).contDiffOn

theorem contDiff_torsion : ContDiff ℝ ∞ (Frenet.torsion η) := by
  show ContDiff ℝ ∞ (fun l => inner ℝ (deriv (Frenet.normal η) l) (Frenet.binormal η l))
  exact (contDiff_infty_iff_deriv.1 (contDiff_normal hs hk)).2.inner ℝ (contDiff_binormal hs hk)

theorem contDiff_wf : ContDiff ℝ ∞ (wf η) := (contDiff_curvature hs hk).pow 2

theorem contDiff_xf : ContDiff ℝ ∞ (xf η) :=
  (contDiff_infty_iff_deriv.1 (contDiff_curvature hs hk)).2.div (contDiff_curvature hs hk)
    fun l => (hk l).ne'

theorem contDiff_yf (lam : ℝ) : ContDiff ℝ ∞ (yf η lam) :=
  (contDiff_torsion hs hk).sub contDiff_const

end Smooth

/-! ### Periodicity of the Frenet data -/

section Periodic

variable (hper : Function.Periodic η P)
include hper

theorem periodic_curvature : Function.Periodic (Frenet.curvature η) P := fun l => by
  unfold Frenet.curvature
  rw [periodic_deriv (periodic_deriv hper)]

theorem periodic_normal : Function.Periodic (Frenet.normal η) P := fun l => by
  unfold Frenet.normal
  rw [periodic_curvature hper, periodic_deriv (periodic_deriv hper)]

theorem periodic_binormal : Function.Periodic (Frenet.binormal η) P := fun l => by
  unfold Frenet.binormal
  rw [periodic_deriv hper, periodic_normal hper]

theorem periodic_torsion : Function.Periodic (Frenet.torsion η) P := fun l => by
  unfold Frenet.torsion
  rw [periodic_deriv (periodic_normal hper), periodic_binormal hper]

theorem periodic_wf : Function.Periodic (wf η) P := fun l => by
  simp only [wf, periodic_curvature hper l]

theorem periodic_xf : Function.Periodic (xf η) P := fun l => by
  simp only [xf, periodic_curvature hper l, periodic_deriv (periodic_curvature hper) l]

theorem periodic_yf (lam : ℝ) : Function.Periodic (yf η lam) P := fun l => by
  simp only [yf, periodic_torsion hper l]

end Periodic

/-! ### Translation of the parameter -/

section Translate

theorem curvature_translate (c : ℝ) :
    Frenet.curvature (fun l => η (l + c)) = fun l => Frenet.curvature η (l + c) := by
  funext l
  unfold Frenet.curvature
  rw [deriv_translate, deriv_translate]

theorem normal_translate (c : ℝ) :
    Frenet.normal (fun l => η (l + c)) = fun l => Frenet.normal η (l + c) := by
  funext l
  unfold Frenet.normal
  rw [curvature_translate, deriv_translate, deriv_translate]

theorem torsion_translate (c : ℝ) :
    Frenet.torsion (fun l => η (l + c)) = fun l => Frenet.torsion η (l + c) := by
  funext l
  unfold Frenet.torsion Frenet.binormal
  rw [normal_translate, deriv_translate, deriv_translate]

theorem wf_translate (c : ℝ) : wf (fun l => η (l + c)) = fun l => wf η (l + c) := by
  funext l
  simp only [wf, curvature_translate]

theorem xf_translate (c : ℝ) : xf (fun l => η (l + c)) = fun l => xf η (l + c) := by
  funext l
  simp only [xf, curvature_translate, deriv_translate]

theorem yf_translate (c : ℝ) (lam : ℝ) :
    yf (fun l => η (l + c)) lam = fun l => yf η lam (l + c) := by
  funext l
  simp only [yf, torsion_translate]

/-- Two magnetic parametrizations of the same core differ by a translation of the parameter. -/
theorem IsAxisParam.exists_translate (hE : IsEquilibrium U B p) (hΓ : Γ ⊆ U) {η₁ η₂ : ℝ → E3}
    {P₁ P₂ : ℝ} (h₁ : IsAxisParam Γ B η₁ P₁) (h₂ : IsAxisParam Γ B η₂ P₂) :
    ∃ c : ℝ, η₂ = fun l => η₁ (l + c) := by
  obtain ⟨c, hc⟩ : η₂ 0 ∈ Set.range η₁ := h₁.range ▸ h₂.mem 0
  refine ⟨c, funext fun t => ?_⟩
  have hW : ∀ x ∈ U, ContDiffAt ℝ 1 B x := fun x hx =>
    (hE.field_smooth.contDiffAt (hE.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have ht := abs_nonneg t
  have h := SmoothFlow.eqOn_Ioo_of_ode (Ω := U) (W := B) (f := η₂)
    (g := fun l => η₁ (l + c)) (a := -(|t| + 1)) (b := |t| + 1) (t₀ := 0) hW
    ⟨by linarith, by linarith⟩
    (fun s _ => ⟨h₂.hasDerivAt s, hΓ (h₂.mem s)⟩)
    (fun s _ => ⟨(h₁.hasDerivAt (s + c)).comp_add_const s c, hΓ (h₁.mem _)⟩)
    (by simp [hc])
  exact h ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

end Translate

end QS.ZeroMoment
