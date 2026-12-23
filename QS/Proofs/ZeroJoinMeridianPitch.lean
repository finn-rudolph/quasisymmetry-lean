module

public import QS.Proofs.ZeroJoinMeridianCoefficients
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Module

/-! The pitch factor I′ is positive even at A = 0. The P and X derivatives of A and the value of m
there require only the local inverse profile, with no assertion on other zeros. -/

@[expose] public section

namespace QS.Meridian

open Set Filter Topology
open scoped ContDiff

noncomputable def Iprime (f : Meridian) (x : E3) := 1 / (f.b x * f.ρ x ^ 2)

theorem pitch_eq (f : Meridian) (x : E3) : f.pitch x = f.A x * f.Iprime x := by
  simp only [pitch, L, Iprime, div_eq_mul_inv, mul_inv, one_mul, mul_assoc]

namespace Regular

variable {f : Meridian} {U : Set E3} (h : f.Regular U) {x : E3}
include h

theorem Iprime_pos (hx : x ∈ U) : 0 < f.Iprime x :=
  one_div_pos.mpr (mul_pos (h.b_pos hx) (pow_pos (h.rho_pos hx) 2))

theorem smooth_Iprime : ContDiffOn ℝ ∞ f.Iprime U :=
  contDiffOn_const.div (h.smooth_b.mul (h.smooth_rho.pow 2))
    (fun _ hx => mul_ne_zero (h.b_pos hx).ne' (pow_ne_zero _ (h.rho_pos hx).ne'))

theorem inv_Iprime (hx : x ∈ U) (φ : ℝ) :
    f.Iprime (rotatePoint f.o f.e φ x) = f.Iprime x := by
  rw [Iprime, h.inv_b hx, h.inv_rho]; rfl

theorem along_A (hx : x ∈ U) (W : E3 → E3) :
    along W f.A x = deriv f.pair (f.ψ x) * along W f.ψ x := by
  have hd := ((h.profile _ hx).differentiableAt (by simp)).hasDerivAt
  have hc := hd.comp_hasFDerivAt x (h.diff h.smooth hx).hasFDerivAt
  change fderiv ℝ (f.pair ∘ f.ψ) x (W x) = deriv f.pair (f.ψ x) * fderiv ℝ f.ψ x (W x)
  rw [hc.fderiv, smul_apply, smul_eq_mul]

theorem TA (hx : x ∈ U) : along f.T f.A x = 0 := by
  rw [h.along_A hx, along, h.T_flux hx, mul_zero]

theorem PA (hx : x ∈ U) : along f.P f.A x = 0 := by
  rw [h.along_A hx, along, h.P_flux hx, mul_zero]

theorem XA (hx : x ∈ U) : along f.X f.A x = deriv f.pair (f.ψ x) := by
  rw [h.along_A hx, along, h.X_flux hx, mul_one]

theorem m_at_zero (hx : x ∈ U) (ha : f.A x = 0) :
    f.m x = deriv f.pair (f.ψ x) * f.Iprime x := by
  have he : f.pitch = fun y => f.A y * f.Iprime y := funext f.pitch_eq
  have hA := h.XA hx
  unfold along at hA
  rw [m, he, fderiv_fun_mul (h.diff h.smooth_A hx) (h.diff h.smooth_Iprime hx),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hA]
  simp only [ha]
  ring

theorem ell_eq (hx : x ∈ U) : f.ℓ x = 1 / (f.b x * f.ρ x) := by
  rw [eq_div_iff (mul_ne_zero (h.b_pos hx).ne' (h.rho_pos hx).ne'), ← mul_assoc,
    h.ell_mul_b_rho hx]

/-- T and X stay in a fixed azimuthal half-plane locally, since E is constant
along both fields. -/
theorem dE_plane (hx : x ∈ U) {w : E3}
    (hw : fderiv ℝ f.R x w = fderiv ℝ f.ρ x w • f.E x) :
    fderiv ℝ f.E x w = 0 := by
  have he : f.R =ᶠ[𝓝 x] (fun z => f.ρ z • f.E z) :=
    eventually_of_mem (h.isOpen.mem_nhds hx) fun _ hy => h.R_eq hy
  rw [he.fderiv_eq, fderiv_fun_smul (h.diff h.smooth_rho hx) (h.diff h.smooth_E hx),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hw
  exact (smul_eq_zero.mp (add_right_cancel (hw.trans (zero_add _).symm))).resolve_left
    (h.rho_pos hx).ne'

theorem dE_T (hx : x ∈ U) : fderiv ℝ f.E x (f.T x) = 0 := by
  apply h.dE_plane hx
  rw [h.dR_T hx, t, h.R_eq hx, smul_smul, div_mul_cancel₀ _ (h.rho_pos hx).ne']

theorem dE_N (hx : x ∈ U) : fderiv ℝ f.E x (f.N x) = 0 := by
  apply h.dE_plane hx
  rw [h.dR_N hx, z, h.R_eq hx, smul_smul, div_mul_cancel₀ _ (h.rho_pos hx).ne']

theorem dE_X (hx : x ∈ U) : fderiv ℝ f.E x (f.X x) = 0 := by
  rw [X, map_smul, h.dE_N hx, smul_zero]

end Regular
end QS.Meridian
