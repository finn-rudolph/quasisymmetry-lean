module

public import QS.Defs.AxialData
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! Pointwise facts on the magnetic axis.

* `eq_on_axis_of_fderiv_field_eq_zero`: a function differentiable on `Γ` whose derivative along
  `B` vanishes there is constant on `Γ` (the axis is one orbit of `B`).
* `fderiv_pressure_field_eq_zero`: force balance gives `B·∇p = 0`; hence `p` is constant on `Γ`.
* `fderiv_fieldTangent_field`: `DT(B) = |B| (DT T)`.
* `fieldCurvature_eq`: at a point with `B·∇F = 0`, `DT T = (DB B) / F`.
* `gradient_strengthSq_eq`: where force balance holds and `dp = 0`, `∇F = 2 DB B`.
* `exists_curved_on_axis`: a closed field line has a curved point (`T` would be constant, and
  `⟨γ, T⟩` strictly increasing along a periodic curve). -/

public section

namespace QS

namespace Axial

open Set Filter Topology

/-- A function whose derivative along `B` vanishes on the magnetic axis is constant there. -/
theorem eq_on_axis_of_fderiv_field_eq_zero {U Γ : Set E3} {B : E3 → E3}
    (hax : IsMagneticAxis U Γ B) {g : E3 → ℝ} (hg : ∀ x ∈ Γ, DifferentiableAt ℝ g x)
    (hgB : ∀ x ∈ Γ, fderiv ℝ g x (B x) = 0) : ∀ x ∈ Γ, ∀ y ∈ Γ, g x = g y := by
  obtain ⟨-, γ, L, hγ, hrange, hder⟩ := hax
  have hmem : ∀ τ, γ τ ∈ Γ := fun τ => hrange ▸ mem_range_self τ
  have hγd : Differentiable ℝ γ := hγ.contDiff.differentiable one_ne_zero
  have hdiff : Differentiable ℝ (g ∘ γ) := fun τ => (hg _ (hmem τ)).comp τ (hγd τ)
  have hderiv : ∀ τ, deriv (g ∘ γ) τ = 0 := by
    intro τ
    rw [fderiv_comp_deriv τ (hg _ (hmem τ)) (hγd τ), hder τ, hgB _ (hmem τ)]
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv
  intro x hx y hy
  rw [← hrange] at hx hy
  obtain ⟨τ, rfl⟩ := hx
  obtain ⟨σ, rfl⟩ := hy
  exact hconst τ σ

/-- Force balance gives `B·∇p = 0`. -/
theorem fderiv_pressure_field_eq_zero {B : E3 → E3} {p : E3 → ℝ} {x : E3}
    (hbal : cross (curl B x) (B x) = gradient p x) : fderiv ℝ p x (B x) = 0 := by
  rw [fderiv_eq_inner_gradient, ← hbal]
  exact inner_cross_self_right _ _

/-- `B = |B| T` where `B ≠ 0`. -/
theorem norm_smul_fieldTangent {B : E3 → E3} {x : E3} (h0 : B x ≠ 0) :
    ‖B x‖ • fieldTangent B x = B x := by
  simp only [fieldTangent, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]

/-- The derivative of the unit tangent along the field: `DT(B) = |B| (DT T)`. -/
theorem fderiv_fieldTangent_field {B : E3 → E3} {x : E3} (h0 : B x ≠ 0) :
    fderiv ℝ (fieldTangent B) x (B x) = ‖B x‖ • fieldCurvature B x := by
  conv_lhs => rw [← norm_smul_fieldTangent h0]
  rw [map_smul]
  rfl

/-- The derivative of `F = |B|²`: `dF(w) = 2 ⟨B, DB w⟩`. -/
theorem fderiv_strengthSq_apply {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x) (w : E3) :
    fderiv ℝ (strengthSq B) x w = 2 * inner ℝ (B x) (fderiv ℝ B x w) := by
  have h := hB.hasFDerivAt.norm_sq
  have hF : strengthSq B = fun y => ‖B y‖ ^ 2 := rfl
  rw [hF, h.fderiv]
  simp

/-- The unit tangent is differentiable where `B` is differentiable and nonzero. -/
theorem differentiableAt_fieldTangent {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x)
    (h0 : B x ≠ 0) : DifferentiableAt ℝ (fieldTangent B) x := by
  have hm : DifferentiableAt ℝ (fun y => ‖B y‖) x := hB.norm ℝ h0
  have hn : DifferentiableAt ℝ (fun y => ‖B y‖⁻¹) x := hm.inv (norm_ne_zero_iff.2 h0)
  exact hn.smul hB

/-- At a point with `B·∇F = 0`, the curvature vector is `(DB B) / F`. -/
theorem fieldCurvature_eq {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x) (h0 : B x ≠ 0)
    (hG : fderiv ℝ (strengthSq B) x (B x) = 0) :
    fieldCurvature B x = (strengthSq B x)⁻¹ • fderiv ℝ B x (B x) := by
  set D := fderiv ℝ B x
  have hmx : ‖B x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  -- the norm and its derivative
  have hm : HasFDerivAt (fun y => ‖B y‖) (fderiv ℝ (fun y => ‖B y‖) x) x :=
    (hB.norm ℝ h0).hasFDerivAt
  set m' := fderiv ℝ (fun y => ‖B y‖) x
  -- `F = m m` gives `dF = 2 m m'`, hence `m'(B) = 0`
  have hF : HasFDerivAt (strengthSq B) (‖B x‖ • m' + ‖B x‖ • m') x := by
    have := hm.mul hm
    have e : strengthSq B = fun y => ‖B y‖ * ‖B y‖ := by
      funext y; simp [strengthSq, sq]
    rw [e]; exact this
  have hm'B : m' (B x) = 0 := by
    rw [hF.fderiv] at hG
    simp only [add_apply, smul_apply, smul_eq_mul] at hG
    have : 2 * ‖B x‖ * m' (B x) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hmx)
    · exact h
  -- the inverse norm
  have hn : HasFDerivAt (fun y => ‖B y‖⁻¹) ((-(‖B x‖ ^ 2)⁻¹) • m') x :=
    (hasDerivAt_inv hmx).comp_hasFDerivAt x hm
  have hT : HasFDerivAt (fieldTangent B)
      (‖B x‖⁻¹ • D + ((-(‖B x‖ ^ 2)⁻¹) • m').smulRight (B x)) x := by
    have := hn.smul hB.hasFDerivAt
    exact this
  rw [fieldCurvature, hT.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, fieldTangent, map_smul, hm'B, mul_zero,
    zero_smul, add_zero, smul_smul, strengthSq, smul_eq_mul]
  congr 1
  rw [sq, mul_inv]

/-- The curvature vector in general: `DT T = DB B / F - ⟨B, DB B⟩ B / F²`. -/
theorem fieldCurvature_eq_general {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x)
    (h0 : B x ≠ 0) :
    fieldCurvature B x = (strengthSq B x)⁻¹ • fderiv ℝ B x (B x) -
      ((strengthSq B x)⁻¹ ^ 2 * inner ℝ (B x) (fderiv ℝ B x (B x))) • B x := by
  set D := fderiv ℝ B x
  have hmx : ‖B x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hm : HasFDerivAt (fun y => ‖B y‖) (fderiv ℝ (fun y => ‖B y‖) x) x :=
    (hB.norm ℝ h0).hasFDerivAt
  set m' := fderiv ℝ (fun y => ‖B y‖) x
  have hF : HasFDerivAt (strengthSq B) (‖B x‖ • m' + ‖B x‖ • m') x := by
    have := hm.mul hm
    have e : strengthSq B = fun y => ‖B y‖ * ‖B y‖ := by
      funext y; simp [strengthSq, sq]
    rw [e]; exact this
  have hm'B : m' (B x) = inner ℝ (B x) (D (B x)) / ‖B x‖ := by
    have h1 := fderiv_strengthSq_apply hB (B x)
    rw [hF.fderiv] at h1
    simp only [add_apply, smul_apply, smul_eq_mul] at h1
    field_simp
    linarith
  have hn : HasFDerivAt (fun y => ‖B y‖⁻¹) ((-(‖B x‖ ^ 2)⁻¹) • m') x :=
    (hasDerivAt_inv hmx).comp_hasFDerivAt x hm
  have hT : HasFDerivAt (fieldTangent B)
      (‖B x‖⁻¹ • D + ((-(‖B x‖ ^ 2)⁻¹) • m').smulRight (B x)) x := hn.smul hB.hasFDerivAt
  rw [fieldCurvature, hT.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, fieldTangent, map_smul,
    hm'B, strengthSq, smul_eq_mul]
  have hinv : (‖B x‖ ^ 2)⁻¹ = ‖B x‖⁻¹ * ‖B x‖⁻¹ := by rw [sq, mul_inv]
  rw [hinv]
  module

/-- The curvature vector is orthogonal to the field. -/
theorem inner_fieldCurvature_field {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x)
    (h0 : B x ≠ 0) : inner ℝ (fieldCurvature B x) (B x) = 0 := by
  rw [fieldCurvature_eq_general hB h0, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm (B x)]
  have hF : strengthSq B x = ‖B x‖ ^ 2 := rfl
  have hF0 : strengthSq B x ≠ 0 := by rw [hF]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  rw [← hF]
  field_simp
  ring

/-- If `DB B` is parallel to `B`, the point is straight. -/
theorem fieldCurvature_eq_zero_of_parallel {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x)
    (h0 : B x ≠ 0) {μ : ℝ} (hμ : fderiv ℝ B x (B x) = μ • B x) : fieldCurvature B x = 0 := by
  rw [fieldCurvature_eq_general hB h0, hμ, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hF : strengthSq B x = ‖B x‖ ^ 2 := rfl
  have hF0 : strengthSq B x ≠ 0 := by rw [hF]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  rw [← hF, smul_smul, ← sub_smul]
  convert zero_smul ℝ (B x) using 2
  field_simp
  ring

/-- Where force balance holds and `dp = 0`: `∇F = 2 DB B`. -/
theorem gradient_strengthSq_eq {B : E3 → E3} {p : E3 → ℝ} {x : E3}
    (hB : DifferentiableAt ℝ B x) (hbal : cross (curl B x) (B x) = gradient p x)
    (hp : fderiv ℝ p x = 0) :
    gradient (strengthSq B) x = (2 : ℝ) • fderiv ℝ B x (B x) := by
  apply ext_inner_right ℝ
  intro w
  rw [← fderiv_eq_inner_gradient, fderiv_strengthSq_apply hB, real_inner_smul_left]
  have hanti := inner_fderiv_sub_inner_fderiv B x (B x) w
  rw [hbal, ← fderiv_eq_inner_gradient, hp, zero_apply] at hanti
  have hc := real_inner_comm (B x) (fderiv ℝ B x w)
  linarith

/-- At a curved point where force balance holds and `dp = 0`, `Z_F = B × ∇F` is not parallel
to `B`. -/
theorem cross_drift_field_ne_zero {B : E3 → E3} {p : E3 → ℝ} {x : E3}
    (hB : DifferentiableAt ℝ B x) (h0 : B x ≠ 0) (hbal : cross (curl B x) (B x) = gradient p x)
    (hp : fderiv ℝ p x = 0) (hc : fieldCurvature B x ≠ 0) :
    cross (cross (B x) (gradient (strengthSq B) x)) (B x) ≠ 0 := by
  intro hz
  rw [cross_cross_eq_left, real_inner_self_eq_norm_sq, sub_eq_zero] at hz
  rw [gradient_strengthSq_eq hB hbal hp] at hz
  have hn : ‖B x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  apply hc
  refine fieldCurvature_eq_zero_of_parallel hB h0
    (μ := inner ℝ ((2 : ℝ) • fderiv ℝ B x (B x)) (B x) / (2 * ‖B x‖ ^ 2)) ?_
  have := congrArg (fun v => ((2 : ℝ) * ‖B x‖ ^ 2)⁻¹ • v) hz
  simp only [smul_smul] at this
  rw [show ((2 : ℝ) * ‖B x‖ ^ 2)⁻¹ * (‖B x‖ ^ 2 * 2) = 1 by field_simp, one_smul] at this
  rw [div_eq_inv_mul]
  exact this

/-- A closed field line has a curved point. -/
theorem exists_curved_on_axis {U Γ : Set E3} {B : E3 → E3} (hax : IsMagneticAxis U Γ B)
    (hB : ∀ x ∈ Γ, DifferentiableAt ℝ B x) (hne : ∀ x ∈ Γ, B x ≠ 0) :
    ∃ x ∈ Γ, 0 < ‖fieldCurvature B x‖ := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hc0 : ∀ x ∈ Γ, fieldCurvature B x = 0 := fun x hx => norm_le_zero_iff.1 (hcon x hx)
  obtain ⟨-, γ, L, hγ, hrange, hder⟩ := hax
  have hmem : ∀ τ, γ τ ∈ Γ := fun τ => hrange ▸ mem_range_self τ
  have hγd : Differentiable ℝ γ := hγ.contDiff.differentiable one_ne_zero
  have hTd : ∀ τ, DifferentiableAt ℝ (fieldTangent B) (γ τ) := fun τ =>
    differentiableAt_fieldTangent (hB _ (hmem τ)) (hne _ (hmem τ))
  -- the tangent is constant along the axis
  have hTconst : ∀ τ σ, fieldTangent B (γ τ) = fieldTangent B (γ σ) := by
    have hdiff : Differentiable ℝ (fieldTangent B ∘ γ) := fun τ => (hTd τ).comp τ (hγd τ)
    refine is_const_of_deriv_eq_zero hdiff fun τ => ?_
    show deriv (fieldTangent B ∘ γ) τ = 0
    rw [fderiv_comp_deriv τ (hTd τ) (hγd τ), hder τ, fderiv_fieldTangent_field (hne _ (hmem τ)),
      hc0 _ (hmem τ), smul_zero]
  set T₀ := fieldTangent B (γ 0)
  -- `⟨T₀, γ⟩` is strictly increasing
  have hh : ∀ τ, HasDerivAt (fun σ => inner ℝ T₀ (γ σ)) (‖B (γ τ)‖) τ := by
    intro τ
    have h1 := (innerSL ℝ T₀).hasFDerivAt.comp_hasDerivAt τ (hγd τ).hasDerivAt
    have e : (innerSL ℝ T₀) (deriv γ τ) = ‖B (γ τ)‖ := by
      have hn : ‖fieldTangent B (γ τ)‖ = 1 := by
        rw [fieldTangent, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne _ (hmem τ)))]
      have hT0 : T₀ = fieldTangent B (γ τ) := (hTconst τ 0).symm
      have hBT := norm_smul_fieldTangent (hne _ (hmem τ))
      rw [innerSL_apply_apply, hder τ]
      calc inner ℝ T₀ (B (γ τ))
          = inner ℝ (fieldTangent B (γ τ)) (‖B (γ τ)‖ • fieldTangent B (γ τ)) := by
            rw [hT0, hBT]
        _ = ‖B (γ τ)‖ * ‖fieldTangent B (γ τ)‖ ^ 2 := by
            rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        _ = ‖B (γ τ)‖ := by rw [hn]; ring
    rw [e] at h1
    exact h1
  have hmono : StrictMono (fun σ => inner ℝ T₀ (γ σ)) :=
    strictMono_of_deriv_pos fun τ => by
      rw [(hh τ).deriv]; exact norm_pos_iff.2 (hne _ (hmem τ))
  have hper : γ L = γ 0 := by simpa using hγ.periodic 0
  have := hmono hγ.period_pos
  simp only [hper] at this
  exact lt_irrefl _ this

end Axial

end QS
