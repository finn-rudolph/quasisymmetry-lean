module

public import QS.Proofs.CoreFormalProjections
import QS.Lib.Vector3

/-! Project the Euclidean strain of W = K - R and the cross product B × K
onto the cylinder frame. In the three test directions the equations have a
common factor of the squared horizontal radius. -/

@[expose] public section
noncomputable section
namespace QS.CoreFormal.Tube
open scoped ContDiff

variable (F : Tube)

def strain (W : F.Field) (x v w : E3) : ℝ :=
  inner ℝ (fderiv ℝ W.val x v) w + inner ℝ v (fderiv ℝ W.val x w)

theorem strain_symm (W : F.Field) (x v w : E3) :
    F.strain W x v w = F.strain W x w v := by
  unfold strain
  rw [real_inner_comm w, real_inner_comm v, add_comm]

variable {x : E3}

theorem apply_strain (hn : F.ev x F.G ≠ 0) (W B : F.Field) (w : E3) :
    F.ev x F.G * F.strain W x (B.val x) w =
      F.ev x (F.P B) * F.strain W x (F.radial x) w +
      F.ev x (F.T B) * F.strain W x (F.az x) w +
      F.ev x F.G * F.ev x (F.Z B) * F.strain W x F.n w := by
  have h := congrArg (fun v => F.strain W x v w) (F.decompose hn (B.val x))
  simp only [strain, map_add, map_smul, inner_add_left, real_inner_smul_left] at h
  simp only [strain, F.P_eq, F.T_eq, F.Z_eq]
  linarith only [h]

theorem xx (hx : x ∈ F.U) (W : F.Field) :
    F.strain W x (F.radial x) (F.radial x) =
      F.ev x (F.X (F.P W) - F.P W) + F.ev x (F.X (F.P W) - F.P W) := by
  rw [strain, map_sub, F.X_in hx, F.p_deriv hx, F.radial_perp, zero_smul, sub_zero,
    F.P_eq, add_sub_cancel_right, real_inner_comm (F.radial x)]

theorem yy (hx : x ∈ F.U) (W : F.Field) :
    F.strain W x F.n F.n = F.ev x (F.Y (F.Z W)) + F.ev x (F.Y (F.Z W)) := by
  rw [strain, F.Y_in hx, F.z_deriv hx, real_inner_comm F.n]

theorem dd (hx : x ∈ F.U) (W : F.Field) :
    F.strain W x (F.az x) (F.az x) =
      F.ev x (F.D (F.T W) + F.P W) + F.ev x (F.D (F.T W) + F.P W) := by
  rw [strain, map_add, F.D_in hx, F.t_deriv hx, F.rot_az, inner_neg_left, F.P_eq,
    real_inner_comm (F.az x)]
  unfold az
  ring

theorem xy (hx : x ∈ F.U) (W : F.Field) :
    F.strain W x (F.radial x) F.n = F.ev x (F.X (F.Z W) + F.Y (F.P W)) := by
  rw [strain, map_add, F.X_in hx, F.Y_in hx, F.z_deriv hx, F.p_deriv hx, F.n_sq,
    one_smul, sub_self, inner_zero_left, add_zero, real_inner_comm F.n]

theorem xd (hx : x ∈ F.U) (W : F.Field) :
    F.strain W x (F.radial x) (F.az x) =
      F.ev x (F.X (F.T W) - F.T W - F.T W + F.D (F.P W)) := by
  rw [strain, map_add, map_sub, map_sub, F.X_in hx, F.D_in hx, F.t_deriv hx, F.p_deriv hx,
    ← F.az_eq, F.az_perp, zero_smul, sub_zero, F.T_eq,
    real_inner_comm (fderiv ℝ W.val x (F.radial x))]
  ring

theorem yd (hx : x ∈ F.U) (W : F.Field) :
    F.strain W x F.n (F.az x) = F.ev x (F.Y (F.T W) + F.D (F.Z W)) := by
  rw [strain, map_add, F.Y_in hx, F.D_in hx, F.t_deriv hx, F.z_deriv hx, cross_self_eq_zero,
    inner_zero_left, add_zero, real_inner_comm (fderiv ℝ W.val x F.n)]

theorem cross_az (x : E3) : cross (F.radial x) (F.az x) = F.ev x F.G • F.n := by
  rw [F.az_eq, cross_cross_eq, real_inner_comm F.n (F.radial x), F.radial_perp,
    zero_smul, sub_zero]
  rfl

/-- Cyclically permute the triple product and expand B. -/
theorem apply_cross (hn : F.ev x F.G ≠ 0) (B : F.Field) (k w : E3) :
    F.ev x F.G * inner ℝ (cross (B.val x) k) w =
      F.ev x (F.P B) * inner ℝ (cross w (F.radial x)) k +
      F.ev x (F.T B) * inner ℝ (cross w (F.az x)) k +
      F.ev x F.G * F.ev x (F.Z B) * inner ℝ (cross w F.n) k := by
  rw [real_inner_comm, ← inner_cross_eq, ← real_inner_smul_left, ← cross_smul_right',
    F.decompose hn]
  simp only [cross_add_right', cross_smul_right', inner_add_left, real_inner_smul_left,
    F.P_eq, F.T_eq, F.Z_eq]

theorem cross_x (hn : F.ev x F.G ≠ 0) (B W : F.Field) :
    F.ev x F.G * inner ℝ (cross (B.val x) (W.val x + F.az x)) (F.radial x) =
      F.ev x (F.T B * F.G * F.Z W - F.G * (F.G * F.Z B) - F.G * F.Z B * F.T W) := by
  rw [F.apply_cross hn, cross_self_eq_zero, F.cross_az, cross_swap (F.radial x) F.n,
    ← F.az_eq]
  simp only [inner_zero_left, inner_neg_left, real_inner_smul_left, inner_add_right,
    F.az_perp, F.az_sq, map_sub, map_mul, F.T_eq, F.Z_eq]
  ring

theorem cross_y (hn : F.ev x F.G ≠ 0) (B W : F.Field) :
    F.ev x F.G * inner ℝ (cross (B.val x) (W.val x + F.az x)) F.n =
      F.ev x (F.G * F.P B + F.P B * F.T W - F.T B * F.P W) := by
  rw [F.apply_cross hn, cross_self_eq_zero, F.rot_az, ← F.az_eq]
  simp only [inner_zero_left, inner_neg_left, inner_add_right, F.radial_az, F.az_sq,
    map_sub, map_add, map_mul, F.T_eq, F.P_eq]
  ring

theorem cross_d (hn : F.ev x F.G ≠ 0) (B W : F.Field) :
    F.ev x F.G * inner ℝ (cross (B.val x) (W.val x + F.az x)) (F.az x) =
      F.ev x (F.G * F.Z B * F.P W - F.G * F.P B * F.Z W) := by
  rw [F.apply_cross hn, cross_self_eq_zero, cross_swap (F.az x) (F.radial x), F.cross_az,
    cross_swap (F.az x) F.n, F.rot_az, neg_neg]
  simp only [inner_zero_left, inner_neg_left, real_inner_smul_left, inner_add_right,
    F.az_perp, F.radial_az, map_sub, map_mul, F.P_eq, F.Z_eq]
  ring

end QS.CoreFormal.Tube
