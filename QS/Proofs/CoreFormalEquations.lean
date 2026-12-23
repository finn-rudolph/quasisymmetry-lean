module

public import QS.Proofs.CoreFormalStrain
public import QS.Proofs.CoreFormalAmbient
import QS.Lib.Vector3

/-! Euclidean data and the projected system. -/

@[expose] public section
noncomputable section
namespace QS.CoreFormal.Tube
open scoped ContDiff

variable {F : Tube}

/-- Smooth fields W = K - R and B, with the geometric identities and
two scalar potentials. -/
structure System (F : Tube) where
  W : F.Field
  B : F.Field
  h : F.S
  H : F.S
  A : F.S
  c : ℝ
  cn : c ≠ 0
  W0 : ∀ x ∈ F.Γ, W.val x = 0
  B0 : ∀ x ∈ F.Γ, B.val x = c • F.az x
  h0 : ∀ x ∈ F.Γ, F.ev x h = 0
  divW : ∀ x ∈ F.U, divergence W.val x = 0
  divB : ∀ x ∈ F.U, divergence B.val x = 0
  commute : ∀ x ∈ F.U, fderiv ℝ B.val x (W.val x + F.az x) =
    fderiv ℝ W.val x (B.val x) + cross F.n (B.val x)
  strain : ∀ x ∈ F.U, ∀ w : E3, F.strain W x (B.val x) w =
    -F.ev x h * inner ℝ (cross (B.val x) (W.val x + F.az x)) w
  transport : ∀ x ∈ F.U, fderiv ℝ h.val x (B.val x) = 0
  potential : ∀ x ∈ F.U, fderiv ℝ H.val x (W.val x + F.az x) = F.ev x h
  invariant : ∀ x ∈ F.U, fderiv ℝ A.val x (W.val x + F.az x) = 0
  norm : ∀ x ∈ F.Γ, fderiv ℝ A.val x F.n = 1

theorem div_row (F : Tube) (W : F.Field) {x : E3} (hx : x ∈ F.U)
    (hn : F.ev x F.G ≠ 0) (h : divergence W.val x = 0) :
    F.ev x (F.X (F.P W) + F.D (F.T W) + F.G * F.Y (F.Z W)) = 0 := by
  have ht := F.trace hn (fderiv ℝ W.val x) h
  rw [map_add, map_add, map_mul, F.X_in hx, F.Y_in hx, F.D_in hx, F.p_deriv hx, F.t_deriv hx,
    F.z_deriv hx, F.radial_perp, zero_smul, sub_zero, F.rot_az, inner_neg_left]
  unfold az at *
  linarith only [ht]

namespace System
variable (S : F.System) {x : E3}

theorem tv (hx : x ∈ F.Γ) : F.ev x (F.T S.B) = S.c * F.r ^ 2 := by
  rw [F.T_eq, S.B0 x hx, real_inner_smul_right, F.az_sq, F.g_core hx]

theorem trace (hx : x ∈ F.Γ) : F.ev x (F.Y (F.G * F.Z S.B)) = -F.ev x (F.X (F.P S.B)) := by
  have he : F.ev x (F.D (F.T S.B)) = 0 := by
    have h := F.along hx (F.T S.B) 0
    have eq : (fun t => F.ev (circ F.o F.n x t) (F.T S.B)) = fun _ => S.c * F.r ^ 2 :=
      funext fun t => S.tv (circ_mem F.circle hx t)
    rw [eq, circ_zero] at h
    exact h.unique (hasDerivAt_const 0 _)
  have hv := F.div_row S.B (F.sub hx) (F.g_ne x hx) (S.divB x (F.sub hx))
  rw [map_add, map_add, he, map_mul] at hv
  rw [F.Y_mul, map_add, map_mul, map_mul, F.Z_eq, S.B0 x hx, real_inner_smul_right,
    F.az_perp, mul_zero, mul_zero, zero_add]
  linarith only [hv]

/-- Pair the bracket with the gradient of the squared horizontal radius.
The two terms involving the derivative of that gradient cancel. -/
theorem commute_p (hx : x ∈ F.U) :
    F.ev x (F.D (F.P S.B)) + fderiv ℝ (F.P S.B).val x (S.W.val x) =
      fderiv ℝ (F.P S.W).val x (S.B.val x) := by
  have hc := S.commute x hx
  rw [map_add] at hc
  have h := congrArg (inner ℝ (F.radial x)) hc
  simp only [inner_add_right] at h
  have hd : inner ℝ (F.radial x) (cross F.n (S.B.val x)) =
      -inner ℝ (F.az x) (S.B.val x) := by
    rw [← inner_cross_eq, cross_swap (F.radial x) F.n, inner_neg_left, F.az_eq]
  rw [hd] at h
  rw [F.D_in hx, F.p_deriv hx, F.p_deriv hx, F.p_deriv hx, F.az_perp, zero_smul, sub_zero,
    inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (S.B.val x) (S.W.val x)]
  unfold az at *
  linarith only [h]

theorem commute_row :
    F.LocalZero (F.G * F.D (F.P S.B) + F.P S.W * F.X (F.P S.B) +
      F.T S.W * F.D (F.P S.B) + F.G * F.Z S.W * F.Y (F.P S.B) -
      (F.P S.B * F.X (F.P S.W) + F.T S.B * F.D (F.P S.W) + F.G * F.Z S.B * F.Y (F.P S.W))) := by
  apply F.near
  intro x hx hn
  simp only [map_sub, map_add, map_mul]
  have h := congrArg (fun a => F.ev x F.G * a) (S.commute_p hx)
  rw [mul_add, F.apply_field hx hn, F.apply_field hx hn] at h
  linarith only [h]

theorem scaled (hx : x ∈ F.U) (hn : F.ev x F.G ≠ 0) (w : E3) :
    F.ev x (F.P S.B) * F.strain S.W x (F.radial x) w +
      F.ev x (F.T S.B) * F.strain S.W x (F.az x) w +
      F.ev x F.G * F.ev x (F.Z S.B) * F.strain S.W x F.n w +
      F.ev x F.G * inner ℝ (cross (S.B.val x) (S.W.val x + F.az x)) w * F.ev x S.h = 0 := by
  rw [← F.apply_strain hn, S.strain x hx]
  ring

theorem radial :
    F.LocalZero (F.T S.B * (F.X (F.T S.W) - F.T S.W - F.T S.W + F.D (F.P S.W)) +
      F.P S.B * (F.X (F.P S.W) - F.P S.W) + F.P S.B * (F.X (F.P S.W) - F.P S.W) +
      F.G * F.Z S.B * (F.X (F.Z S.W) + F.Y (F.P S.W)) +
      (F.T S.B * F.G * F.Z S.W - F.G * (F.G * F.Z S.B) - F.G * F.Z S.B * F.T S.W)*S.h) := by
  apply F.near
  intro x hx hn
  have h := S.scaled hx hn (F.radial x)
  rw [F.xx hx, F.strain_symm _ _ (F.az x), F.xd hx, F.strain_symm _ _ F.n, F.xy hx,
    F.cross_x hn] at h
  simp only [map_add, map_mul, map_sub] at h ⊢
  linarith only [h]

theorem vertical :
    F.LocalZero (F.T S.B * (F.Y (F.T S.W) + F.D (F.Z S.W)) +
      F.P S.B * (F.X (F.Z S.W) + F.Y (F.P S.W)) + F.G * F.Z S.B * F.Y (F.Z S.W) +
      F.G * F.Z S.B * F.Y (F.Z S.W) +
      (F.G * F.P S.B + F.P S.B * F.T S.W - F.T S.B * F.P S.W)*S.h) := by
  apply F.near
  intro x hx hn
  have h := S.scaled hx hn F.n
  rw [F.xy hx, F.strain_symm _ _ (F.az x), F.yd hx, F.yy hx, F.cross_y hn] at h
  simp only [map_add, map_mul, map_sub] at h ⊢
  linarith only [h]

theorem angular :
    F.LocalZero (F.T S.B * (F.D (F.T S.W) + F.P S.W) + F.T S.B * (F.D (F.T S.W) + F.P S.W) +
      F.P S.B * (F.X (F.T S.W) - F.T S.W - F.T S.W + F.D (F.P S.W)) +
      F.G * F.Z S.B * (F.Y (F.T S.W) + F.D (F.Z S.W)) +
      (F.G * F.Z S.B * F.P S.W - F.G * F.P S.B * F.Z S.W)*S.h) := by
  apply F.near
  intro x hx hn
  have h := S.scaled hx hn (F.az x)
  rw [F.xd hx, F.dd hx, F.yd hx, F.cross_d hn] at h
  simp only [map_add, map_mul, map_sub] at h ⊢
  linarith only [h]

end System
end QS.CoreFormal.Tube
