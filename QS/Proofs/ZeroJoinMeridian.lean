module

public import QS.Proofs.ZeroJoinFrame
import QS.Proofs.PropagateFlow
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! The meridional frame. The order is T = E × N, so T × E = N and the poloidal term of the
reference is **positive** bT. The geometry only needs a smooth invariant submersion off the
axis and a smooth pairing profile. The collar for the actual averaged primitive is built
separately. -/

@[expose] public section

namespace QS

open Set
open scoped ContDiff

/-- Origin, unit axis, reference flux and pairing as a function of flux. -/
structure Meridian where
  o : E3
  e : E3
  ψ : E3 → ℝ
  pair : ℝ → ℝ

namespace Meridian

variable (f : Meridian)
noncomputable section


def R := rotationField f.o f.e
def ρ (x : E3) := ‖f.R x‖
def E (x : E3) := (f.ρ x)⁻¹ • f.R x
def b (x : E3) := ‖gradient f.ψ x‖ / f.ρ x
def ℓ (x : E3) := ‖gradient f.ψ x‖⁻¹
def N (x : E3) := f.ℓ x • gradient f.ψ x
def T (x : E3) := cross (f.E x) (f.N x)
def X (x : E3) := f.ℓ x • f.N x
def A (x : E3) := f.pair (f.ψ x)
def L (x : E3) := f.A x / f.b x
def pitch (x : E3) := f.L x / f.ρ x ^ 2
def η (x : E3) := f.L x * f.pitch x
def P (x : E3) := f.T x + f.pitch x • f.R x
def star (x : E3) := f.b x • f.P x
def k (x : E3) := inner ℝ (fderiv ℝ f.T x (f.T x)) (f.N x)
def q (x : E3) := inner ℝ (fderiv ℝ f.T x (f.N x)) (f.N x)
def t (x : E3) := fderiv ℝ f.ρ x (f.T x) / f.ρ x
def z (x : E3) := fderiv ℝ f.ρ x (f.N x) / f.ρ x
def g (x : E3) := fderiv ℝ f.b x (f.T x) / f.b x
def m (x : E3) := fderiv ℝ f.pitch x (f.X x) - f.ℓ x * f.k x * f.pitch x

def a (v : E3 → E3) (x : E3) := inner ℝ (v x) (f.T x)
def d (v : E3 → E3) (x : E3) := inner ℝ (v x) (f.N x)
def u (v : E3 → E3) (x : E3) := inner ℝ (v x) (f.E x) / f.ρ x
def y (v : E3 → E3) (x : E3) := f.a v x + f.L x * f.u v x

end

/-- Regularity on an invariant open collar, with no restriction on zeros of the pairing. -/
structure Regular (U : Set E3) : Prop where
  isOpen : IsOpen U
  unit : ‖f.e‖ = 1
  stable : ∀ x ∈ U, ∀ φ, rotatePoint f.o f.e φ x ∈ U
  invariant : ∀ x φ, f.ψ (rotatePoint f.o f.e φ x) = f.ψ x
  smooth : ContDiffOn ℝ ∞ f.ψ U
  profile : ∀ x ∈ U, ContDiffAt ℝ ∞ f.pair (f.ψ x)
  axis : ∀ x ∈ U, f.R x ≠ 0
  submersion : ∀ x ∈ U, gradient f.ψ x ≠ 0

theorem smooth_R : ContDiff ℝ ∞ f.R := contDiff_rotationField _ _
theorem equiv_R (x : E3) : IsEquivariantAlong f.o f.e f.R x := rotationField_equivariant _ _ _

namespace Regular

variable {f : Meridian} {U : Set E3} (h : f.Regular U) {x : E3}
include h

theorem rho_pos (hx : x ∈ U) : 0 < f.ρ x := norm_pos_iff.mpr (h.axis x hx)
theorem b_pos (hx : x ∈ U) : 0 < f.b x :=
  div_pos (norm_pos_iff.mpr (h.submersion x hx)) (h.rho_pos hx)
theorem ell_pos (hx : x ∈ U) : 0 < f.ℓ x :=
  inv_pos.mpr (norm_pos_iff.mpr (h.submersion x hx))

theorem ell_mul_b_rho (hx : x ∈ U) : f.ℓ x * f.b x * f.ρ x = 1 := by
  have hρ := (h.rho_pos hx).ne'
  have := norm_ne_zero_iff.mpr (h.submersion x hx)
  unfold ℓ b
  field_simp

theorem smooth_grad : ContDiffOn ℝ ∞ (gradient f.ψ) U := contDiffOn_gradient h.smooth h.isOpen
theorem smooth_rho : ContDiffOn ℝ ∞ f.ρ U := f.smooth_R.contDiffOn.norm ℝ h.axis
theorem smooth_E : ContDiffOn ℝ ∞ f.E U :=
  (h.smooth_rho.inv fun _ hx => (h.rho_pos hx).ne').smul f.smooth_R.contDiffOn
theorem smooth_b : ContDiffOn ℝ ∞ f.b U :=
  (h.smooth_grad.norm ℝ h.submersion).div h.smooth_rho fun _ hx => (h.rho_pos hx).ne'
theorem smooth_ell : ContDiffOn ℝ ∞ f.ℓ U :=
  (h.smooth_grad.norm ℝ h.submersion).inv fun _ hx => norm_ne_zero_iff.mpr (h.submersion _ hx)
theorem smooth_N : ContDiffOn ℝ ∞ f.N U := h.smooth_ell.smul h.smooth_grad
theorem smooth_T : ContDiffOn ℝ ∞ f.T U := contDiffOn_cross h.smooth_E h.smooth_N
theorem smooth_X : ContDiffOn ℝ ∞ f.X U := h.smooth_ell.smul h.smooth_N
theorem smooth_A : ContDiffOn ℝ ∞ f.A U := fun x hx =>
  ((h.profile x hx).comp x (h.smooth.contDiffAt (h.isOpen.mem_nhds hx))).contDiffWithinAt
theorem smooth_L : ContDiffOn ℝ ∞ f.L U := h.smooth_A.div h.smooth_b fun _ hx => (h.b_pos hx).ne'
theorem smooth_omega : ContDiffOn ℝ ∞ f.pitch U :=
  h.smooth_L.div (h.smooth_rho.pow 2) fun _ hx => pow_ne_zero _ (h.rho_pos hx).ne'
theorem smooth_eta : ContDiffOn ℝ ∞ f.η U := h.smooth_L.mul h.smooth_omega
theorem smooth_P : ContDiffOn ℝ ∞ f.P U :=
  h.smooth_T.add (h.smooth_omega.smul f.smooth_R.contDiffOn)
theorem smooth_star : ContDiffOn ℝ ∞ f.star U := h.smooth_b.smul h.smooth_P

theorem diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : E3 → F}
    (hw : ContDiffOn ℝ ∞ w U) (hx : x ∈ U) : DifferentiableAt ℝ w x :=
  (hw.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem R_flux (hx : x ∈ U) : fderiv ℝ f.ψ x (f.R x) = 0 := by
  have hd := hasDerivAt_rotatePoint (o := f.o) h.unit x 0
  rw [rotatePoint_zero] at hd
  have hd₀ : HasFDerivAt f.ψ (fderiv ℝ f.ψ x) (rotatePoint f.o f.e 0 x) := by
    rw [rotatePoint_zero]; exact (h.diff h.smooth hx).hasFDerivAt
  have hd' := hd₀.comp_hasDerivAt (0 : ℝ) hd
  exact hd'.unique ((hasDerivAt_const (0 : ℝ) (f.ψ x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (h.invariant x)))

theorem norm_E (hx : x ∈ U) : ‖f.E x‖ = 1 := by
  rw [E, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (h.rho_pos hx))]
  exact inv_mul_cancel₀ (h.rho_pos hx).ne'

theorem norm_N (hx : x ∈ U) : ‖f.N x‖ = 1 := by
  rw [N, norm_smul, Real.norm_eq_abs, abs_of_pos (h.ell_pos hx)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.submersion x hx))

theorem EN (hx : x ∈ U) : inner ℝ (f.E x) (f.N x) = 0 := by
  rw [real_inner_comm, N, E, inner_smul_left, inner_smul_right, ← fderiv_eq_inner_gradient,
    h.R_flux hx, mul_zero, mul_zero]

theorem norm_T (hx : x ∈ U) : ‖f.T x‖ = 1 := by
  have hn := norm_cross_sq_eq (f.E x) (f.N x)
  rw [h.norm_E hx, h.norm_N hx, h.EN hx] at hn
  unfold T
  nlinarith [norm_nonneg (cross (f.E x) (f.N x))]

theorem cross_TE (hx : x ∈ U) : cross (f.T x) (f.E x) = f.N x := by
  rw [cross_swap, T, cross_cross_eq, h.EN hx, real_inner_self_eq_norm_sq, h.norm_E hx]
  simp

theorem R_eq (hx : x ∈ U) : f.R x = f.ρ x • f.E x := by
  rw [E, smul_smul, mul_inv_cancel₀ (h.rho_pos hx).ne', one_smul]

theorem grad_eq (hx : x ∈ U) : gradient f.ψ x = ‖gradient f.ψ x‖ • f.N x := by
  rw [N, ℓ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (h.submersion x hx)), one_smul]

theorem X_flux (hx : x ∈ U) : fderiv ℝ f.ψ x (f.X x) = 1 := by
  rw [fderiv_eq_inner_gradient, X, inner_smul_right, h.grad_eq hx, inner_smul_left,
    real_inner_self_eq_norm_sq, h.norm_N hx, RCLike.conj_to_real, one_pow, mul_one]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.submersion x hx))

theorem T_flux (hx : x ∈ U) : fderiv ℝ f.ψ x (f.T x) = 0 := by
  rw [fderiv_eq_inner_gradient, h.grad_eq hx, inner_smul_left, real_inner_comm,
    T, inner_cross_self_right, mul_zero]

theorem P_flux (hx : x ∈ U) : fderiv ℝ f.ψ x (f.P x) = 0 := by
  rw [P, map_add, map_smul, h.R_flux hx, h.T_flux hx, smul_zero, add_zero]

/-- Completeness of the signed frame. -/
theorem expand (hx : x ∈ U) (w : E3) :
    w = inner ℝ w (f.T x) • f.T x + inner ℝ w (f.N x) • f.N x +
      inner ℝ w (f.E x) • f.E x := by
  have he := eq_frame_sum (h.norm_E hx) (h.norm_N hx) (h.EN hx) w
  unfold T
  exact he.trans (by abel)

theorem decompose (hx : x ∈ U) (v : E3 → E3) :
    v x = f.a v x • f.T x + f.d v x • f.N x + f.u v x • f.R x := by
  rw [h.R_eq hx, u, smul_smul, div_mul_cancel₀ _ (h.rho_pos hx).ne']
  exact h.expand hx _

theorem bT (hx : x ∈ U) :
    f.ρ x ^ 2 • (f.b x • f.T x) = cross (f.R x) (gradient f.ψ x) := by
  rw [T, E, N, cross_smul_left', cross_smul_right', smul_smul, smul_smul, smul_smul]
  have hρ := (h.rho_pos hx).ne'
  have hψ := norm_ne_zero_iff.mpr (h.submersion x hx)
  rw [show f.ρ x ^ 2 * f.b x * (f.ρ x)⁻¹ * f.ℓ x = 1 by unfold b ℓ; field_simp, one_smul]

theorem star_reconstruction (hx : x ∈ U) :
    f.ρ x ^ 2 • f.star x = cross (f.R x) (gradient f.ψ x) + f.A x • f.R x := by
  rw [star, P, smul_add, smul_add, h.bT hx, smul_smul, smul_smul]
  have hρ := (h.rho_pos hx).ne'
  have hb := (h.b_pos hx).ne'
  rw [show f.ρ x ^ 2 * f.b x * f.pitch x = f.A x by unfold pitch L; field_simp]

end Regular
end Meridian
end QS
