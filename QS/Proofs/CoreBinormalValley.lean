module

public import QS.Proofs.CoreBinormalDescent
public import QS.Proofs.CoreBinormalPlanes
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Two test coordinates for the lower jets. The first is the signed normal
derivative of Ψ. On its zero level the second is the axial height. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e : E3} {W Γ U : Set E3} {B K : E3 → E3} {p s b Ψ : E3 → ℝ}
    {I : Set ℝ} {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ σ r c : ℝ}

@[expose] noncomputable def radial (o x : E3) := o - x
@[expose] noncomputable def height (o e x : E3) := inner ℝ e (x - o)
@[expose] noncomputable def centerTest (o : E3) (Ψ : E3 → ℝ) (σ : ℝ) (y : E3) :=
  σ * inner ℝ (gradient Ψ y) (radial o y)
@[expose] noncomputable def alongCenter (o e : E3) (b : E3 → ℝ) (y : E3) :=
  fderiv ℝ b y (radial o y) • e - fderiv ℝ b y e • radial o y

theorem radial_smooth (o : E3) : ContDiff ℝ ∞ (radial o) := contDiff_const.sub contDiff_id

theorem height_smooth (o e : E3) : ContDiff ℝ ∞ (height o e) :=
  contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)

theorem height_d (o e x v : E3) : fderiv ℝ (height o e) x v = inner ℝ e v := by
  unfold height
  change fderiv ℝ (fun t : E3 => inner ℝ e (id t - o)) x v = _
  rw [fderiv_inner_apply ℝ (differentiableAt_const _) (differentiableAt_id.sub_const _)]
  rw [fderiv_sub_const]
  simp

theorem height_core (hΓ : IsAxisCircle Γ o e r) (hx : x ∈ Γ) : height o e x = 0 := by
  rw [hΓ.2.2] at hx
  rw [height, real_inner_comm]
  exact hx.1

theorem center_smooth (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W) (o : E3) (σ : ℝ) :
    ContDiffOn ℝ ∞ (centerTest o Ψ σ) W :=
  contDiffOn_const.mul ((contDiffOn_gradient hΨ hW).inner ℝ (radial_smooth o).contDiffOn)

theorem along_smooth (hW : IsOpen W) (hb : ContDiffOn ℝ ∞ b W) (o e : E3) :
    ContDiffOn ℝ ∞ (alongCenter o e b) W := by
  have hd := hb.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hr : ContDiffOn ℝ ∞ (radial o) W := (radial_smooth o).contDiffOn
  exact ((hd.clm_apply hr).smul contDiffOn_const).sub ((hd.clm_apply contDiffOn_const).smul hr)

theorem along_killed (o e : E3) (b : E3 → ℝ) (x : E3) :
    fderiv ℝ b x (alongCenter o e b x) = 0 := by
  rw [alongCenter, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem center_eq (hΨ : DifferentiableAt ℝ Ψ x) (Ψ₀ : ℝ) :
    centerTest o Ψ σ x = fderiv ℝ (signed Ψ Ψ₀ σ) x (radial o x) := by
  rw [signed_d hΨ, fderiv_eq_inner_gradient]; rfl

theorem center_core (hx : x ∈ Γ) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (o : E3) (σ : ℝ) : centerTest o Ψ σ x = 0 := by
  rw [centerTest, ← fderiv_eq_inner_gradient, hC.critical x hx, zero_apply, mul_zero]

theorem center_speed (hΓ : IsAxisCircle Γ o e r) (hx : x ∈ Γ)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hU : IsOpen U) (hxU : x ∈ U) (fr : IsKernelFrame B K p Ψ o e r c x)
    (hsig : HasPrimitiveSignature Γ K Ψ 1 σ) (hσ : σ ≠ 0) :
    0 < fderiv ℝ (centerTest o Ψ σ) x (radial o x) := by
  have hd := ((contDiffOn_gradient hC.extended.primitive.smooth hU).contDiffAt
    (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hr := (radial_smooth o).differentiable (by simp) x
  have he : fderiv ℝ (centerTest o Ψ σ) x (radial o x) =
      σ * inner ℝ (radial o x) (primitiveHessian Ψ x (radial o x)) := by
    unfold centerTest
    rw [fderiv_const_mul (hd.inner ℝ hr), smul_apply, smul_eq_mul,
      fderiv_inner_apply ℝ hd hr, ← fderiv_eq_inner_gradient, hC.critical x hx, zero_apply,
      zero_add, real_inner_comm]
    rfl
  rw [he]
  refine lt_of_le_of_ne (hsig.semidefinite _ hx _) (Ne.symm (mul_ne_zero hσ ?_))
  have hr2 : ‖o - x‖ ^ 2 ≠ 0 := by
    rw [hΓ.2.2] at hx
    rw [norm_sub_rev, hx.2]
    exact pow_ne_zero 2 hΓ.2.1.ne'
  rw [fr.hessian_eq, radial, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero fr.shear_ne hr2) (pow_ne_zero 2 hΓ.2.1.ne')) hr2

theorem along_speed (hΓ : IsAxisCircle Γ o e r) (hx : x ∈ Γ)
    (hb : 0 < fderiv ℝ b x (radial o x)) :
    0 < fderiv ℝ (height o e) x (alongCenter o e b x) := by
  have hh := height_core hΓ hx
  rw [height] at hh
  rw [height_d, alongCenter, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hΓ.1, one_pow,
    radial, ← neg_sub x o, inner_neg_right, hh, neg_zero, mul_zero, sub_zero, mul_one]
  simpa only [radial, neg_sub] using hb

theorem frame_det (hΓ : IsAxisCircle Γ o e r) (hx : x ∈ Γ)
    (fr : IsKernelFrame B K p Ψ o e r c x) (hc : 0 < c) :
    inner ℝ (cross (radial o x) e) (B x) ≠ 0 := by
  have heq : cross (radial o x) e = rotationField o e x := by
    rw [radial, ← neg_sub x o, cross_neg_left', cross_swap, neg_neg, rotationField]
  rw [heq, fr.field_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, rotationField,
    norm_cross_sq_eq, hΓ.1, show inner ℝ e (x - o) = 0 from height_core hΓ hx]
  rw [hΓ.2.2] at hx
  rw [hx.2, one_pow, one_mul, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero]
  exact mul_ne_zero hc.ne' (pow_ne_zero 2 hΓ.2.1.ne')

/-- A critical point along the center level is a critical point of h. -/
theorem along_critical (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hxU : x ∈ U) (hΨ : DifferentiableAt ℝ Ψ x)
    (hdet : inner ℝ (cross (radial o x) e) (B x) ≠ 0)
    (hb : 0 < fderiv ℝ (centerTest o Ψ σ) x (radial o x))
    (h0 : centerTest o Ψ σ x = 0)
    (ht : fderiv ℝ (signed Ψ Ψ₀ σ) x (alongCenter o e (centerTest o Ψ σ) x) = 0) :
    fderiv ℝ (signed Ψ Ψ₀ σ) x = 0 := by
  let h := signed Ψ Ψ₀ σ
  have hr : fderiv ℝ h x (radial o x) = 0 := (center_eq hΨ Ψ₀).symm.trans h0
  rw [alongCenter, map_sub, map_smul, map_smul, hr, smul_zero, sub_zero, smul_eq_mul] at ht
  have he : fderiv ℝ h x e = 0 := (mul_eq_zero.mp ht).resolve_left hb.ne'
  have hB : fderiv ℝ h x (B x) = 0 := by
    unfold h
    rw [signed_d hΨ, fderiv_eq_inner_gradient,
      hC.extended.primitive.gradient_eq x hxU, inner_cross_self_left, mul_zero]
  rw [fderiv_eq_inner_gradient] at hr he hB
  have hh := smul_of_inner_eq_zero hr he
  have hh' := congrArg (fun z => inner ℝ z (B x)) hh
  simp only [real_inner_smul_left, hB, mul_zero] at hh'
  have hz := (mul_eq_zero.mp hh'.symm).resolve_right hdet
  have hn : cross (radial o x) e ≠ 0 := by
    intro hne
    exact hdet (by rw [hne, inner_zero_left])
  rw [hz, zero_smul] at hh
  have hv := (smul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  ext v
  change fderiv ℝ h x v = 0
  rw [fderiv_eq_inner_gradient, hv, inner_zero_left]

end QS.CoreBinormal
