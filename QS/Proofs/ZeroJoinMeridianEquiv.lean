module

public import QS.Proofs.ZeroJoinMeridian
import QS.Proofs.ZeroJoinStrain
import QS.Proofs.PropagateFlow
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! Rotational symmetry and scalar Fourier modes for the signed frame. -/

@[expose] public section

namespace QS.Meridian

open Set Real
open scoped ContDiff

variable {f : Meridian} {U : Set E3} {x : E3}

/-- Equivariance gives vanishing bracket with the angular field. -/
theorem commute_of_equiv {W : E3 → E3} (he : ‖f.e‖ = 1)
    (hw : IsEquivariantAlong f.o f.e W x) (hd : DifferentiableAt ℝ W x) :
    VectorField.lieBracket ℝ f.R W x = 0 := by
  have ht := hasDerivAt_rotatePoint (o := f.o) he x 0
  rw [rotatePoint_zero] at ht
  have hd₀ : HasFDerivAt W (fderiv ℝ W x) (rotatePoint f.o f.e 0 x) := by
    rw [rotatePoint_zero]; exact hd.hasFDerivAt
  have hw' := hd₀.comp_hasDerivAt (0 : ℝ) ht
  have he' := hasDerivAt_rotatePoint (o := 0) he (W x) 0
  rw [rotatePoint_zero] at he'
  have he'' : HasDerivAt (fun φ => rotateVector f.e φ (W x)) (cross f.e (W x)) 0 := by
    simpa [rotatePoint, rotationField] using he'
  rw [VectorField.lieBracket, sub_eq_zero, R, (hasFDerivAt_rotationField _ _ _).fderiv,
    crossLeftCLM_apply]
  exact hw'.unique (he''.congr_of_eventuallyEq (Filter.Eventually.of_forall hw))

namespace Regular

variable (h : f.Regular U)
include h

theorem equiv_grad (hx : x ∈ U) : IsEquivariantAlong f.o f.e (gradient f.ψ) x :=
  fun φ => gradient_equivariant h.unit (fun z => h.invariant z φ)
    (h.diff h.smooth (h.stable x hx φ))

theorem inv_rho (x : E3) (φ : ℝ) : f.ρ (rotatePoint f.o f.e φ x) = f.ρ x := by
  rw [ρ, f.equiv_R x φ, norm_rotateVector h.unit]; rfl

theorem inv_ell (hx : x ∈ U) (φ : ℝ) : f.ℓ (rotatePoint f.o f.e φ x) = f.ℓ x := by
  rw [ℓ, h.equiv_grad hx φ, norm_rotateVector h.unit]; rfl

theorem inv_b (hx : x ∈ U) (φ : ℝ) : f.b (rotatePoint f.o f.e φ x) = f.b x := by
  rw [b, h.equiv_grad hx φ, norm_rotateVector h.unit, h.inv_rho]; rfl

theorem inv_L (hx : x ∈ U) (φ : ℝ) : f.L (rotatePoint f.o f.e φ x) = f.L x := by
  rw [L, A, h.invariant, h.inv_b hx]; rfl

theorem inv_pitch (hx : x ∈ U) (φ : ℝ) :
    f.pitch (rotatePoint f.o f.e φ x) = f.pitch x := by
  rw [pitch, h.inv_L hx, h.inv_rho]; rfl

theorem equiv_E (x : E3) : IsEquivariantAlong f.o f.e f.E x :=
  (f.equiv_R x).smul (f := fun y => (f.ρ y)⁻¹) fun φ => by rw [h.inv_rho]

theorem equiv_N (hx : x ∈ U) : IsEquivariantAlong f.o f.e f.N x :=
  (h.equiv_grad hx).smul (h.inv_ell hx)

theorem equiv_T (hx : x ∈ U) : IsEquivariantAlong f.o f.e f.T x :=
  IsEquivariantAlong.cross h.unit (h.equiv_E x) (h.equiv_N hx)

theorem equiv_X (hx : x ∈ U) : IsEquivariantAlong f.o f.e f.X x :=
  (h.equiv_N hx).smul (h.inv_ell hx)

theorem equiv_P (hx : x ∈ U) : IsEquivariantAlong f.o f.e f.P x := fun φ => by
  rw [P, h.equiv_T hx φ, h.inv_pitch hx, f.equiv_R x φ, P, rotateVector_add, rotateVector_smul]

theorem equiv_star (hx : x ∈ U) : IsEquivariantAlong f.o f.e f.star x :=
  (h.equiv_P hx).smul (h.inv_b hx)

theorem commute_RX (hx : x ∈ U) : VectorField.lieBracket ℝ f.R f.X x = 0 :=
  commute_of_equiv h.unit (h.equiv_X hx) (h.diff h.smooth_X hx)

theorem commute_RP (hx : x ∈ U) : VectorField.lieBracket ℝ f.R f.P x = 0 :=
  commute_of_equiv h.unit (h.equiv_P hx) (h.diff h.smooth_P hx)

theorem commute_RT (hx : x ∈ U) : VectorField.lieBracket ℝ f.R f.T x = 0 :=
  commute_of_equiv h.unit (h.equiv_T hx) (h.diff h.smooth_T hx)

theorem commute_RN (hx : x ∈ U) : VectorField.lieBracket ℝ f.R f.N x = 0 :=
  commute_of_equiv h.unit (h.equiv_N hx) (h.diff h.smooth_N hx)

variable {v : E3 → E3}

theorem smooth_a (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (f.a v) U := hv.inner ℝ h.smooth_T
theorem smooth_d (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (f.d v) U := hv.inner ℝ h.smooth_N
theorem smooth_u (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (f.u v) U :=
  (hv.inner ℝ h.smooth_E).div h.smooth_rho fun _ hx => (h.rho_pos hx).ne'
theorem smooth_y (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (f.y v) U :=
  (h.smooth_a hv).add (h.smooth_L.mul (h.smooth_u hv))

end Regular
end QS.Meridian
