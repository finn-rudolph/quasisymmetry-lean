module

public import QS.Proofs.ZeroJoinMeridianCalculus
import QS.Proofs.ZeroJoinStrain
import QS.Proofs.PropagateFlow
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! The three frame columns of the derivative of v, and the trace.
R is the generator, of length ρ. It is not the unit azimuthal vector. -/

@[expose] public section

namespace QS.Meridian

open Set Filter Topology
open scoped ContDiff

/-- Differentiation of a scalar along a vector field. -/
noncomputable def along (W : E3 → E3) (u : E3 → ℝ) (x : E3) := fderiv ℝ u x (W x)

noncomputable def Q (f : Meridian) (v : E3 → E3) (x : E3) :=
  f.t x * f.a v x + f.z x * f.d v x + along f.R (f.u v) x

variable {f : Meridian} {U : Set E3} {x : E3} {v : E3 → E3}

theorem R_invariant {g : E3 → ℝ} (he : ‖f.e‖ = 1) (hg : DifferentiableAt ℝ g x)
    (hinv : ∀ φ, g (rotatePoint f.o f.e φ x) = g x) : along f.R g x = 0 := by
  have ht := hasDerivAt_rotatePoint (o := f.o) he x 0
  rw [rotatePoint_zero] at ht
  have hd : HasFDerivAt g (fderiv ℝ g x) (rotatePoint f.o f.e 0 x) := by
    rw [rotatePoint_zero]; exact hg.hasFDerivAt
  exact (hd.comp_hasDerivAt (0:ℝ) ht).unique
    ((hasDerivAt_const (0:ℝ) (g x)).congr_of_eventuallyEq (Eventually.of_forall hinv))

theorem along_P (f : Meridian) (g : E3 → ℝ) (x : E3) :
    along f.P g x = along f.T g x + f.pitch x * along f.R g x := by
  rw [along, P, map_add, map_smul]; rfl

theorem along_X (f : Meridian) (g : E3 → ℝ) (x : E3) :
    along f.X g x = f.ℓ x * along f.N g x := by
  rw [along, X, map_smul]; rfl

namespace Regular

variable (h : f.Regular U)
include h

theorem R_L (hx : x ∈ U) : along f.R f.L x = 0 :=
  R_invariant h.unit (h.diff h.smooth_L hx) (h.inv_L hx)

theorem dR_R (hx : x ∈ U) : fderiv ℝ f.R x (f.R x) =
    -(f.ρ x ^ 2 * f.t x) • f.T x - (f.ρ x ^ 2 * f.z x) • f.N x := by
  have hp : ∀ (w : E3) (c : ℝ), fderiv ℝ f.R x w = c • f.R x →
      inner ℝ (fderiv ℝ f.R x (f.R x)) w = -(f.ρ x ^ 2 * c) := by
    intro w c hw
    have he := inner_cross_add_inner_cross f.e (f.R x) w
    rw [← f.R_deriv x, ← f.R_deriv x w, hw, inner_smul_right, real_inner_self_eq_norm_sq] at he
    unfold ρ; linarith
  have he : inner ℝ (fderiv ℝ f.R x (f.R x)) (f.E x) = 0 := by
    rw [E, inner_smul_right, R_deriv, inner_cross_self_right, mul_zero]
  refine (h.expand hx _).trans ?_
  rw [hp _ _ (h.dR_T hx), hp _ _ (h.dR_N hx), he, zero_smul, add_zero, neg_smul,
    neg_smul, sub_eq_add_neg]

theorem derivative_decomposition (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) (W : E3 → E3) :
    fderiv ℝ v x (W x) =
      (along W (f.a v) x • f.T x + f.a v x • fderiv ℝ f.T x (W x)) +
      (along W (f.d v) x • f.N x + f.d v x • fderiv ℝ f.N x (W x)) +
      (along W (f.u v) x • f.R x + f.u v x • fderiv ℝ f.R x (W x)) := by
  have he : v =ᶠ[𝓝 x] f.a v • f.T + f.d v • f.N + f.u v • f.R :=
    eventually_of_mem (h.isOpen.mem_nhds hx) fun _ hy => h.decompose hy v
  have ha := h.diff (h.smooth_a hv) hx
  have hd := h.diff (h.smooth_d hv) hx
  have hu := h.diff (h.smooth_u hv) hx
  have ht := h.diff h.smooth_T hx
  have hn := h.diff h.smooth_N hx
  have hr := h.diff f.smooth_R.contDiffOn hx
  rw [he.fderiv_eq, fderiv_add ((ha.smul ht).add (hd.smul hn)) (hu.smul hr),
    fderiv_add (ha.smul ht) (hd.smul hn), fderiv_smul ha ht, fderiv_smul hd hn, fderiv_smul hu hr]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, along]
  abel

theorem dv_T (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    fderiv ℝ v x (f.T x) =
      (along f.T (f.a v) x - f.k x * f.d v x) • f.T x +
      (along f.T (f.d v) x + f.k x * f.a v x) • f.N x +
      (along f.T (f.u v) x + f.t x * f.u v x) • f.R x := by
  rw [h.derivative_decomposition hv hx, h.dT_T hx, h.dN_T hx, h.dR_T hx]
  module

theorem dv_N (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    fderiv ℝ v x (f.N x) =
      (along f.N (f.a v) x - f.q x * f.d v x) • f.T x +
      (along f.N (f.d v) x + f.q x * f.a v x) • f.N x +
      (along f.N (f.u v) x + f.z x * f.u v x) • f.R x := by
  rw [h.derivative_decomposition hv hx, h.dT_N hx, h.dN_N hx, h.dR_N hx]
  module

theorem dv_R (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    fderiv ℝ v x (f.R x) =
      (along f.R (f.a v) x - f.ρ x ^ 2 * f.t x * f.u v x) • f.T x +
      (along f.R (f.d v) x - f.ρ x ^ 2 * f.z x * f.u v x) • f.N x +
      f.Q v x • f.R x := by
  rw [h.derivative_decomposition hv hx, h.dT_R hx, h.dN_R hx, h.dR_R hx, Q]
  module

/-- The trace computed in (T,N,E). -/
theorem trace (v : E3 → E3) (hx : x ∈ U) :
    divergence v x = inner ℝ (fderiv ℝ v x (f.T x)) (f.T x) +
      inner ℝ (fderiv ℝ v x (f.N x)) (f.N x) +
      inner ℝ (fderiv ℝ v x (f.E x)) (f.E x) := by
  have hd : ∀ i : Fin 3, partialDeriv v x i i =
      f.T x i * fderiv ℝ v x (f.T x) i +
      f.N x i * fderiv ℝ v x (f.N x) i +
      f.E x i * fderiv ℝ v x (f.E x) i := by
    intro i
    have he := congrArg (fun w : E3 => fderiv ℝ v x w i)
      (h.expand hx (EuclideanSpace.single i 1))
    simpa [partialDeriv, EuclideanSpace.inner_single_left] using he
  rw [divergence_eq_sum3, hd, hd, hd, inner_eq_coords, inner_eq_coords, inner_eq_coords]
  ring

theorem trace_R (v : E3 → E3) (hx : x ∈ U) :
    divergence v x = inner ℝ (fderiv ℝ v x (f.T x)) (f.T x) +
      inner ℝ (fderiv ℝ v x (f.N x)) (f.N x) +
      inner ℝ (fderiv ℝ v x (f.R x)) (f.R x) / f.ρ x^2 := by
  rw [h.trace v hx, h.R_eq hx, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hρ := (h.rho_pos hx).ne'
  field_simp

theorem proj_T (hx : x ∈ U) (a d u : ℝ) :
    inner ℝ (a • f.T x + d • f.N x + u • f.R x) (f.T x) = a := by
  rw [real_inner_comm, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, h.norm_T hx, TN, h.TR hx]
  ring

theorem proj_N (hx : x ∈ U) (a d u : ℝ) :
    inner ℝ (a • f.T x + d • f.N x + u • f.R x) (f.N x) = d := by
  rw [real_inner_comm, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, h.norm_N hx, real_inner_comm _ (f.N x), TN,
    h.NR hx]
  ring

theorem proj_R (hx : x ∈ U) (a d u : ℝ) :
    inner ℝ (a • f.T x + d • f.N x + u • f.R x) (f.R x) = u * f.ρ x ^ 2 := by
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, h.TR hx, h.NR hx,
    real_inner_self_eq_norm_sq, mul_zero, zero_add, ρ]

theorem divergence_components (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    divergence v x = (along f.T (f.a v) x - f.k x * f.d v x) +
      (along f.N (f.d v) x + f.q x * f.a v x) + f.Q v x := by
  rw [h.trace_R v hx, h.dv_T hv hx, h.dv_N hv hx, h.dv_R hv hx, h.proj_T hx, h.proj_N hx,
    h.proj_R hx, mul_div_cancel_right₀ _ (pow_ne_zero _ (h.rho_pos hx).ne')]

end Regular
end QS.Meridian
