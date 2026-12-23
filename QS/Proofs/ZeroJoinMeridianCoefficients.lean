module

public import QS.Proofs.ZeroJoinMeridianComponents
import QS.Proofs.ZeroJoinMean
import QS.Proofs.ZeroJoinStrain
import QS.Proofs.PropagateFlow
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The signed curvature, logarithmic slopes
and bracket coefficients are smooth and rotation invariant even at inflections. -/

public section

namespace QS.Meridian.Regular

open Set Filter Topology
open scoped ContDiff

variable {f : Meridian} {U : Set E3} (h : f.Regular U) {x : E3}
include h

theorem smooth_along {W : E3 → E3} {u : E3 → ℝ} (hw : ContDiffOn ℝ ∞ W U)
    (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (along W u) U :=
  (hu.fderiv_of_isOpen h.isOpen (by simp)).clm_apply hw

theorem smooth_k : ContDiffOn ℝ ∞ f.k U :=
  ((h.smooth_T.fderiv_of_isOpen h.isOpen (by simp)).clm_apply h.smooth_T).inner ℝ h.smooth_N

theorem smooth_q : ContDiffOn ℝ ∞ f.q U :=
  ((h.smooth_T.fderiv_of_isOpen h.isOpen (by simp)).clm_apply h.smooth_N).inner ℝ h.smooth_N

theorem smooth_t : ContDiffOn ℝ ∞ f.t U :=
  (h.smooth_along h.smooth_T h.smooth_rho).div h.smooth_rho (fun _ hx => (h.rho_pos hx).ne')

theorem smooth_z : ContDiffOn ℝ ∞ f.z U :=
  (h.smooth_along h.smooth_N h.smooth_rho).div h.smooth_rho (fun _ hx => (h.rho_pos hx).ne')

theorem smooth_g : ContDiffOn ℝ ∞ f.g U :=
  (h.smooth_along h.smooth_T h.smooth_b).div h.smooth_b (fun _ hx => (h.b_pos hx).ne')

theorem smooth_m : ContDiffOn ℝ ∞ f.m U :=
  (h.smooth_along h.smooth_X h.smooth_omega).sub
    ((h.smooth_ell.mul h.smooth_k).mul h.smooth_omega)

/-- Differentiation along an equivariant vector field preserves scalar invariance. -/
theorem inv_along {W : E3 → E3} {u : E3 → ℝ} (hu : ContDiffOn ℝ ∞ u U)
    (hi : ∀ z ∈ U, ∀ φ, u (rotatePoint f.o f.e φ z) = u z)
    (hx : x ∈ U) (hw : IsEquivariantAlong f.o f.e W x) (φ : ℝ) :
    along W u (rotatePoint f.o f.e φ x) = along W u x := by
  have he : u ∘ rotatePoint f.o f.e φ =ᶠ[𝓝 x] u :=
    eventually_of_mem (h.isOpen.mem_nhds hx) fun _ hz => hi _ hz φ
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [((h.diff hu (h.stable x hx φ)).hasFDerivAt.comp x
    (hasFDerivAt_rotatePoint _ _ _ _)).fderiv] at hd
  rw [along, along, ← hd, ContinuousLinearMap.comp_apply, rotateCLM_apply, hw φ]

/-- Rotation equivariance for the spatial derivative in a rotating direction. -/
theorem equiv_derivative {W V : E3 → E3} (hv : ContDiffOn ℝ ∞ V U)
    (hi : ∀ z ∈ U, IsEquivariantAlong f.o f.e V z)
    (hx : x ∈ U) (hw : IsEquivariantAlong f.o f.e W x) :
    IsEquivariantAlong f.o f.e (fun z => fderiv ℝ V z (W z)) x := by
  intro φ
  have he : V ∘ rotatePoint f.o f.e φ =ᶠ[𝓝 x] (rotateCLM f.e φ) ∘ V := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    rw [Function.comp_apply, hi y hy φ, Function.comp_apply, rotateCLM_apply]
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [((h.diff hv (h.stable x hx φ)).hasFDerivAt.comp x (hasFDerivAt_rotatePoint _ _ _ _)).fderiv,
    ((rotateCLM f.e φ).hasFDerivAt.comp x (h.diff hv hx).hasFDerivAt).fderiv] at hd
  have heq := congrArg (fun L => L (W x)) hd
  simp only [ContinuousLinearMap.comp_apply, rotateCLM_apply, ← hw φ] at heq
  exact heq

theorem inv_inner {V W : E3 → E3} (hv : IsEquivariantAlong f.o f.e V x)
    (hw : IsEquivariantAlong f.o f.e W x) (φ : ℝ) :
    inner ℝ (V (rotatePoint f.o f.e φ x)) (W (rotatePoint f.o f.e φ x)) =
      inner ℝ (V x) (W x) := by
  rw [hv φ, hw φ, inner_rotateVector_left, rotateVector_neg_rotateVector h.unit]

theorem inv_k (hx : x ∈ U) (φ : ℝ) : f.k (rotatePoint f.o f.e φ x) = f.k x :=
  h.inv_inner (h.equiv_derivative h.smooth_T (fun _ hz => h.equiv_T hz) hx (h.equiv_T hx))
    (h.equiv_N hx) φ

theorem inv_q (hx : x ∈ U) (φ : ℝ) : f.q (rotatePoint f.o f.e φ x) = f.q x :=
  h.inv_inner (h.equiv_derivative h.smooth_T (fun _ hz => h.equiv_T hz) hx (h.equiv_N hx))
    (h.equiv_N hx) φ

theorem inv_t (hx : x ∈ U) (φ : ℝ) : f.t (rotatePoint f.o f.e φ x) = f.t x :=
  congrArg₂ (· / ·)
    (h.inv_along h.smooth_rho (fun z _ => h.inv_rho z) hx (h.equiv_T hx) φ) (h.inv_rho x φ)

theorem inv_z (hx : x ∈ U) (φ : ℝ) : f.z (rotatePoint f.o f.e φ x) = f.z x :=
  congrArg₂ (· / ·)
    (h.inv_along h.smooth_rho (fun z _ => h.inv_rho z) hx (h.equiv_N hx) φ) (h.inv_rho x φ)

theorem inv_g (hx : x ∈ U) (φ : ℝ) : f.g (rotatePoint f.o f.e φ x) = f.g x := by
  rw [h.g_eq (h.stable x hx φ), h.inv_q hx, h.inv_t hx, h.g_eq hx]

theorem inv_m (hx : x ∈ U) (φ : ℝ) : f.m (rotatePoint f.o f.e φ x) = f.m x := by
  have h1 := h.inv_along h.smooth_omega (fun _ hz => h.inv_pitch hz) hx (h.equiv_X hx) φ
  unfold along at h1
  rw [m, h1, h.inv_ell hx, h.inv_k hx, h.inv_pitch hx]; rfl

end QS.Meridian.Regular
