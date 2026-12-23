module

public import QS.Proofs.ZeroJoinMeridianEquiv
import QS.Proofs.ZeroJoinStrain
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! Signed plane derivatives and brackets. We get the transverse coefficient from the closed
one-form dψ, before computing any divergence. -/

public section

namespace QS.Meridian

open Set Filter Topology VectorField
open scoped ContDiff

variable {f : Meridian} {U : Set E3} {x : E3}

theorem TE (f : Meridian) (x : E3) : inner ℝ (f.T x) (f.E x) = 0 := inner_cross_self_left _ _
theorem TN (f : Meridian) (x : E3) : inner ℝ (f.T x) (f.N x) = 0 := inner_cross_self_right _ _

theorem vanishing_deriv {g : E3 → ℝ} {c : ℝ} (ho : IsOpen U) (hx : x ∈ U)
    (hg : ∀ y ∈ U, g y = c) : fderiv ℝ g x = 0 := by
  have he : g =ᶠ[𝓝 x] (fun _ => c) := eventually_of_mem (ho.mem_nhds hx) hg
  rw [he.fderiv_eq, fderiv_const_apply]

theorem R_deriv (f : Meridian) (x w : E3) : fderiv ℝ f.R x w = cross f.e w := by
  rw [R, (hasFDerivAt_rotationField _ _ _).fderiv, crossLeftCLM_apply]

namespace Regular
variable (h : f.Regular U)
include h

theorem deriv_orthog {v w : E3 → E3} {c : ℝ} (hv : ContDiffOn ℝ ∞ v U)
    (hw : ContDiffOn ℝ ∞ w U) (hc : ∀ y ∈ U, inner ℝ (v y) (w y) = c)
    (hx : x ∈ U) (z : E3) :
    inner ℝ (fderiv ℝ v x z) (w x) = -inner ℝ (v x) (fderiv ℝ w x z) := by
  have he := fderiv_inner_apply ℝ (h.diff hv hx) (h.diff hw hx) z
  rw [vanishing_deriv h.isOpen hx hc, zero_apply] at he
  exact eq_neg_of_add_eq_zero_right he.symm

theorem deriv_unit {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U)
    (hn : ∀ y ∈ U, ‖v y‖ = 1) (hx : x ∈ U) (z : E3) :
    inner ℝ (fderiv ℝ v x z) (v x) = 0 := by
  have he := h.deriv_orthog hv hv (c := 1) (fun y hy => by
    rw [real_inner_self_eq_norm_sq, hn y hy, one_pow]) hx z
  rw [real_inner_comm _ (v x)] at he
  linarith

omit h in
theorem eE (f : Meridian) (x : E3) : inner ℝ f.e (f.E x) = 0 := by
  rw [E, inner_smul_right, R, rotationField, real_inner_comm, inner_cross_self_left, mul_zero]

theorem dR_T_N (hx : x ∈ U) : inner ℝ (fderiv ℝ f.R x (f.T x)) (f.N x) = 0 := by
  rw [R_deriv, inner_cross_eq, T, cross_cross_eq_left, h.EN hx, zero_smul, zero_sub,
    inner_neg_right, inner_smul_right, eE f x, mul_zero, neg_zero]

theorem dR_N_T (hx : x ∈ U) : inner ℝ (fderiv ℝ f.R x (f.N x)) (f.T x) = 0 := by
  rw [R_deriv, inner_cross_eq, cross_swap, inner_neg_right, ← inner_cross_eq,
    ← R_deriv, h.dR_T_N hx, neg_zero]

/-- In the meridional plane, changes of R are parallel to E. -/
theorem dR_plane (hx : x ∈ U) (w : E3)
    (ht : inner ℝ (fderiv ℝ f.R x w) (f.T x) = 0)
    (hn : inner ℝ (fderiv ℝ f.R x w) (f.N x) = 0) :
    fderiv ℝ f.R x w = fderiv ℝ f.ρ x w • f.E x := by
  have he : f.R =ᶠ[𝓝 x] (fun z => f.ρ z • f.E z) :=
    eventually_of_mem (h.isOpen.mem_nhds hx) fun _ hy => h.R_eq hy
  have hE := h.deriv_unit h.smooth_E (fun _ hy => h.norm_E hy) hx w
  have hi : inner ℝ (fderiv ℝ f.R x w) (f.E x) = fderiv ℝ f.ρ x w := by
    rw [he.fderiv_eq, fderiv_fun_smul (h.diff h.smooth_rho hx) (h.diff h.smooth_E hx)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, hE, real_inner_self_eq_norm_sq, h.norm_E hx,
      mul_zero, zero_add, one_pow, mul_one]
  exact (h.expand hx _).trans (by rw [ht, hn, hi, zero_smul, zero_smul, zero_add, zero_add])

theorem dR_T (hx : x ∈ U) : fderiv ℝ f.R x (f.T x) = f.t x • f.R x := by
  rw [h.dR_plane hx _ (by rw [R_deriv, inner_cross_self_right]) (h.dR_T_N hx), h.R_eq hx,
    t, smul_smul, div_mul_cancel₀ _ (h.rho_pos hx).ne']

theorem dR_N (hx : x ∈ U) : fderiv ℝ f.R x (f.N x) = f.z x • f.R x := by
  rw [h.dR_plane hx _ (h.dR_N_T hx) (by rw [R_deriv, inner_cross_self_right]), h.R_eq hx,
    z, smul_smul, div_mul_cancel₀ _ (h.rho_pos hx).ne']

theorem dT_R (hx : x ∈ U) : fderiv ℝ f.T x (f.R x) = f.t x • f.R x :=
  (sub_eq_zero.mp (h.commute_RT hx)).trans (h.dR_T hx)

theorem dN_R (hx : x ∈ U) : fderiv ℝ f.N x (f.R x) = f.z x • f.R x :=
  (sub_eq_zero.mp (h.commute_RN hx)).trans (h.dR_N hx)

theorem TR (hx : x ∈ U) : inner ℝ (f.T x) (f.R x) = 0 := by
  rw [h.R_eq hx, inner_smul_right, TE, mul_zero]

theorem NR (hx : x ∈ U) : inner ℝ (f.N x) (f.R x) = 0 := by
  rw [h.R_eq hx, inner_smul_right, real_inner_comm, h.EN hx, mul_zero]

private theorem deriv_plane {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v U)
    (hor : ∀ y ∈ U, inner ℝ (v y) (f.R y) = 0)
    (hx : x ∈ U) {w : E3} {c : ℝ} (hw : fderiv ℝ f.R x w = c • f.R x) :
    inner ℝ (fderiv ℝ v x w) (f.E x) = 0 := by
  have hd := h.deriv_orthog hv f.smooth_R.contDiffOn hor hx w
  rw [hw, inner_smul_right, hor x hx, mul_zero, neg_zero] at hd
  rw [E, inner_smul_right, hd, mul_zero]

theorem dT_T (hx : x ∈ U) : fderiv ℝ f.T x (f.T x) = f.k x • f.N x := by
  have hd := h.deriv_plane h.smooth_T (fun _ hy => h.TR hy) hx (h.dR_T hx)
  have ht := h.deriv_unit h.smooth_T (fun _ hy => h.norm_T hy) hx (f.T x)
  exact (h.expand hx _).trans (by rw [hd, ht, zero_smul, zero_smul, zero_add, add_zero]; rfl)

theorem dT_N (hx : x ∈ U) : fderiv ℝ f.T x (f.N x) = f.q x • f.N x := by
  have hd := h.deriv_plane h.smooth_T (fun _ hy => h.TR hy) hx (h.dR_N hx)
  have ht := h.deriv_unit h.smooth_T (fun _ hy => h.norm_T hy) hx (f.N x)
  exact (h.expand hx _).trans (by rw [hd, ht, zero_smul, zero_smul, zero_add, add_zero]; rfl)

theorem dN_plane (hx : x ∈ U) {w : E3} {c : ℝ} (hw : fderiv ℝ f.R x w = c • f.R x) :
    fderiv ℝ f.N x w = -inner ℝ (fderiv ℝ f.T x w) (f.N x) • f.T x := by
  have hd := h.deriv_plane h.smooth_N (fun _ hy => h.NR hy) hx hw
  have hn := h.deriv_unit h.smooth_N (fun _ hy => h.norm_N hy) hx w
  have ht := h.deriv_orthog h.smooth_N h.smooth_T
    (c := 0) (fun y _ => by rw [real_inner_comm, TN]) hx w
  rw [real_inner_comm _ (f.N x)] at ht
  exact (h.expand hx _).trans (by rw [hd, hn, ht, zero_smul, zero_smul, add_zero, add_zero])

theorem dN_T (hx : x ∈ U) : fderiv ℝ f.N x (f.T x) = -f.k x • f.T x :=
  h.dN_plane hx (h.dR_T hx)

theorem dN_N (hx : x ∈ U) : fderiv ℝ f.N x (f.N x) = -f.q x • f.T x :=
  h.dN_plane hx (h.dR_N hx)

private theorem bracket_XT_aux (hx : x ∈ U) :
    lieBracket ℝ f.X f.T x =
      (f.ℓ x * f.k x) • f.T x +
        (f.ℓ x * f.q x - fderiv ℝ f.ℓ x (f.T x)) • f.N x := by
  unfold X
  rw [lieBracket_smul_left (h.diff h.smooth_ell hx) (h.diff h.smooth_N hx),
    lieBracket, h.dT_N hx, h.dN_T hx]
  module

/-- The commutator of the transverse and tangent fields kills ψ. -/
theorem bracket_XT_flux (hx : x ∈ U) : fderiv ℝ f.ψ x (lieBracket ℝ f.X f.T x) = 0 := by
  rw [fderiv_apply_lieBracket (h.smooth.contDiffAt (h.isOpen.mem_nhds hx)) (by simp)
      (h.diff h.smooth_X hx) (h.diff h.smooth_T hx),
    vanishing_deriv h.isOpen hx (g := fun y => fderiv ℝ f.ψ y (f.T y)) (fun _ hy => h.T_flux hy),
    vanishing_deriv h.isOpen hx (g := fun y => fderiv ℝ f.ψ y (f.X y)) (fun _ hy => h.X_flux hy)]
  simp

/-- The identity `T ℓ = q ℓ` follows from `X ψ = 1`. -/
theorem T_ell (hx : x ∈ U) : fderiv ℝ f.ℓ x (f.T x) = f.q x * f.ℓ x := by
  have he := h.bracket_XT_flux hx
  have hn : fderiv ℝ f.ψ x (f.N x) ≠ 0 := by
    intro hn
    have h1 := h.X_flux hx
    rw [X, map_smul, hn, smul_zero] at h1
    exact zero_ne_one h1
  rw [h.bracket_XT_aux hx, map_add, map_smul, map_smul, h.T_flux hx, smul_zero, zero_add,
    smul_eq_mul] at he
  rw [mul_comm]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)).symm

theorem bracket_XT (hx : x ∈ U) :
    lieBracket ℝ f.X f.T x = (f.ℓ x * f.k x) • f.T x := by
  rw [h.bracket_XT_aux hx, h.T_ell hx, mul_comm (f.q x), sub_self, zero_smul, add_zero]

/-- The bracket `[X, P]` includes the pitch derivative even when `A` vanishes. -/
theorem bracket_XP (hx : x ∈ U) :
    lieBracket ℝ f.X f.P x = (f.ℓ x * f.k x) • f.P x + f.m x • f.R x := by
  have hr : DifferentiableAt ℝ f.R x := h.diff f.smooth_R.contDiffOn hx
  have hw := h.diff h.smooth_omega hx
  have hxr : lieBracket ℝ f.X f.R x = 0 := by
    rw [lieBracket_swap, h.commute_RX hx, neg_zero]
  change lieBracket ℝ f.X (f.T + fun y => f.pitch y • f.R y) x = _
  rw [lieBracket_add_right (h.diff h.smooth_T hx) (show DifferentiableAt ℝ (fun y => f.pitch y • f.R y) x from hw.smul hr), h.bracket_XT hx,
    lieBracket_smul_right hw hr, hxr, smul_zero, add_zero, P, m]
  module

theorem g_eq (hx : x ∈ U) : f.g x = -f.q x - f.t x := by
  have he := vanishing_deriv h.isOpen hx (g := fun y => f.ℓ y * f.b y * f.ρ y)
    (fun _ hy => h.ell_mul_b_rho hy)
  have h1 := congrArg (fun L => L (f.T x)) he
  have hℓ := h.diff h.smooth_ell hx
  have hb := h.diff h.smooth_b hx
  rw [fderiv_fun_mul (show DifferentiableAt ℝ (fun y => f.ℓ y * f.b y) x from hℓ.mul hb) (h.diff h.smooth_rho hx), fderiv_fun_mul hℓ hb] at h1
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, h.T_ell hx] at h1
  have hρ := (h.rho_pos hx).ne'
  have hb0 := (h.b_pos hx).ne'
  have hℓ0 := (h.ell_pos hx).ne'
  unfold g t
  field_simp
  apply mul_left_cancel₀ hℓ0
  linear_combination h1

end Regular
end QS.Meridian
