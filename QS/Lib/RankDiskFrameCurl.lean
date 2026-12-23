module

public import QS.Statements.RankOneDisk
import QS.Lib.RankDiskFrameAxis
import QS.Lib.RankDiskFrame
import QS.Lib.RankDiskFrameJet
import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskFrenet
import QS.Lib.FrenetPlanar
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The curl of the covariant pairing at the axis of a strength disk, and the physical tilt
equation of `RankOneDisk`.

`curl_center`: in the diagonal gauge, the difference of `∂_y covariant_x` and
`∂_x covariant_y` at the center is
`2 Λ(0) = ⟪∂ₗX_x, X_y⟫ - ⟪∂ₗX_y, X_x⟫ + H_xx |X_y|² + H_yy |X_x|²`. With the first-order frame
(`Xx_center`, `Xy_center`) and Frenet–Serret, `⟪∂ₗX_x, X_y⟫ = K s' + s k k' + τ` and
`⟪∂ₗX_y, X_x⟫ = -τ + s k k'`, which gives (`tilt_center`)
`2 Λ(0) = K s' + 2τ + H_xx K + H_yy (K⁻¹ + s² K)`, `K = k²`. -/

@[expose] public section

namespace QS.RankDisk

open QS.RankOne Filter Topology
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

section

variable (hd : IsStrengthDisk V B p d)
include hd

theorem H_contDiffAt : ContDiffAt ℝ ∞ d.H 0 :=
  hd.H_smooth.contDiffAt ((base_isOpen d).mem_nhds (zero_mem_base' hd))

theorem fderiv_fderiv_H_symm (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ d.H) 0 v w = fderiv ℝ (fderiv ℝ d.H) 0 w v :=
  (H_contDiffAt hd).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) v w

/-- The curl of the covariant pairing at the center, in the diagonal gauge. -/
theorem curl_center (hdiag : BoozerDisk.jet d.H 1 1 = 0) (l : ℝ) :
    2 * d.Λ 0 =
      inner ℝ (fderiv ℝ (fderiv ℝ d.X) (l, 0) (1, 0, 0) (0, 1, 0)) (d.Xy (l, 0)) -
      inner ℝ (fderiv ℝ (fderiv ℝ d.X) (l, 0) (1, 0, 0) (0, 0, 1)) (d.Xx (l, 0)) +
      fderiv ℝ (fderiv ℝ d.H) 0 (1, 0) (1, 0) * ‖d.Xy (l, 0)‖ ^ 2 +
      fderiv ℝ (fderiv ℝ d.H) 0 (0, 1) (0, 1) * ‖d.Xx (l, 0)‖ ^ 2 := by
  have hu := center_mem hd l
  have hx := covariant_x_center hd l (0, 0, 1)
  have hy := covariant_y_center hd l (0, 1, 0)
  rw [fderiv_chartField_center hd l] at hx hy
  have hm : fderiv ℝ (fderiv ℝ d.H) 0 (1, 0) (0, 1) = 0 := by
    rw [← Frame.jet_one_one (base_isOpen d) hd.H_smooth (zero_mem_base' hd)]
    exact hdiag
  have hm' : fderiv ℝ (fderiv ℝ d.H) 0 (0, 1) (1, 0) = 0 := by
    rw [fderiv_fderiv_H_symm hd]
    exact hm
  rw [fderiv_fderiv_X_symm hd hu (0, 0, 1) (1, 0, 0)] at hx
  rw [fderiv_fderiv_X_symm hd hu (0, 1, 0) (1, 0, 0),
    fderiv_fderiv_X_symm hd hu (0, 1, 0) (0, 0, 1)] at hy
  simp only [inner_add_left, inner_smul_left, hm, hm', inner_tangent_Xy hd l,
    inner_tangent_Xx hd l, real_inner_self_eq_norm_sq, RCLike.conj_to_real] at hx hy
  simp only [zero_mul, neg_zero, zero_add, add_zero, mul_zero, mul_one, one_mul] at hx hy
  linarith

/-! ### Derivatives of the first-order frame along the axis -/

theorem inner_dXx_binormal (l : ℝ) :
    inner ℝ (fderiv ℝ (fderiv ℝ d.X) (l, 0) (1, 0, 0) (0, 1, 0)) (Frenet.binormal d.axis l) =
      deriv d.tilt l * Frenet.curvature d.axis l +
        d.tilt l * deriv (Frenet.curvature d.axis) l +
        Frenet.torsion d.axis l / Frenet.curvature d.axis l := by
  have hγ := hd.smooth_axis
  have hu := hd.unit_speed
  have hk := hd.curvature_pos
  have hA := (hasDerivAt_fderiv_X_center hd l (0, 1, 0)).inner ℝ
    (Frame.hasDerivAt_binormal hγ hu hk l)
  have hs : HasDerivAt d.tilt (deriv d.tilt l) l :=
    ((tilt_contDiff hd).differentiable (by simp) l).hasDerivAt
  have hkk : HasDerivAt (Frenet.curvature d.axis) (deriv (Frenet.curvature d.axis) l) l :=
    ((curvature_contDiff hγ hk).differentiable (by simp) l).hasDerivAt
  have e : (fun t => inner ℝ (fderiv ℝ d.X (t, 0) (0, 1, 0)) (Frenet.binormal d.axis t)) =
      fun t => d.tilt t * Frenet.curvature d.axis t :=
    funext fun t => inner_Xx_binormal hd t
  rw [e] at hA
  have h := hA.unique (hs.mul hkk)
  have hN : inner ℝ (fderiv ℝ d.X (l, 0) (0, 1, 0)) (Frenet.normal d.axis l) =
      (Frenet.curvature d.axis l)⁻¹ := inner_Xx_normal hd l
  rw [inner_smul_right, hN] at h
  rw [div_eq_mul_inv]
  linarith

theorem inner_dXy_normal (l : ℝ) :
    inner ℝ (fderiv ℝ (fderiv ℝ d.X) (l, 0) (1, 0, 0) (0, 0, 1)) (Frenet.normal d.axis l) =
      -(Frenet.curvature d.axis l * Frenet.torsion d.axis l) := by
  have hγ := hd.smooth_axis
  have hu := hd.unit_speed
  have hk := hd.curvature_pos
  have h := inner_deriv_sum_eq_zero (hasDerivAt_fderiv_X_center hd l (0, 0, 1))
    (Frame.hasDerivAt_normal hγ hu hk l) (c := 0) (fun t => inner_Xy_normal hd t)
  have hXy : fderiv ℝ d.X (l, 0) (0, 0, 1) = Frenet.curvature d.axis l • Frenet.binormal d.axis l :=
    Xy_center hd l
  rw [hXy] at h
  simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    Frame.inner_tangent_binormal, real_inner_comm (deriv d.axis l) (Frenet.binormal d.axis l),
    real_inner_self_eq_norm_sq, Frame.norm_binormal hγ hu hk l] at h
  linarith

theorem inner_dXy_binormal (l : ℝ) :
    inner ℝ (fderiv ℝ (fderiv ℝ d.X) (l, 0) (1, 0, 0) (0, 0, 1)) (Frenet.binormal d.axis l) =
      deriv (Frenet.curvature d.axis) l := by
  have hγ := hd.smooth_axis
  have hu := hd.unit_speed
  have hk := hd.curvature_pos
  have hA := (hasDerivAt_fderiv_X_center hd l (0, 0, 1)).inner ℝ
    (Frame.hasDerivAt_binormal hγ hu hk l)
  have hkk : HasDerivAt (Frenet.curvature d.axis) (deriv (Frenet.curvature d.axis) l) l :=
    ((curvature_contDiff hγ hk).differentiable (by simp) l).hasDerivAt
  have e : (fun t => inner ℝ (fderiv ℝ d.X (t, 0) (0, 0, 1)) (Frenet.binormal d.axis t)) =
      Frenet.curvature d.axis :=
    funext fun t => inner_Xy_binormal hd t
  rw [e] at hA
  have h := hA.unique hkk
  have hXy : fderiv ℝ d.X (l, 0) (0, 0, 1) = Frenet.curvature d.axis l • Frenet.binormal d.axis l :=
    Xy_center hd l
  rw [hXy] at h
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_comm (Frenet.normal d.axis l) (Frenet.binormal d.axis l),
    Frame.inner_normal_binormal] at h
  linarith

theorem norm_Xx_sq (l : ℝ) :
    ‖d.Xx (l, 0)‖ ^ 2 = (Frenet.curvature d.axis l)⁻¹ ^ 2 +
      (d.tilt l * Frenet.curvature d.axis l) ^ 2 := by
  have hγ := hd.smooth_axis
  have hu := hd.unit_speed
  have hk := hd.curvature_pos
  rw [← real_inner_self_eq_norm_sq, Xx_center hd l]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, Frame.norm_normal hk l,
    Frame.norm_binormal hγ hu hk l, Frame.inner_normal_binormal,
    real_inner_comm (Frenet.normal d.axis l) (Frenet.binormal d.axis l)]
  ring

theorem norm_Xy_sq (l : ℝ) : ‖d.Xy (l, 0)‖ ^ 2 = Frenet.curvature d.axis l ^ 2 := by
  rw [Xy_center hd l, norm_smul, mul_pow, Frame.norm_binormal hd.smooth_axis hd.unit_speed
    hd.curvature_pos l, Real.norm_eq_abs, sq_abs, one_pow, mul_one]

/-- **The physical tilt equation** at every longitude, in the diagonal gauge:
`2 Λ(0) = K s' + 2τ + H_xx K + H_yy (K⁻¹ + s² K)` with `K = k²`. -/
theorem tilt_center (hdiag : BoozerDisk.jet d.H 1 1 = 0) (l : ℝ) :
    2 * d.Λ 0 = Frenet.curvature d.axis l ^ 2 * deriv d.tilt l + 2 * Frenet.torsion d.axis l +
      fderiv ℝ (fderiv ℝ d.H) 0 (1, 0) (1, 0) * Frenet.curvature d.axis l ^ 2 +
      fderiv ℝ (fderiv ℝ d.H) 0 (0, 1) (0, 1) *
        ((Frenet.curvature d.axis l)⁻¹ ^ 2 + d.tilt l ^ 2 * Frenet.curvature d.axis l ^ 2) := by
  have hk := (hd.curvature_pos l).ne'
  have hc := curl_center hd hdiag l
  have hA : inner ℝ (fderiv ℝ (fderiv ℝ d.X) (l, 0) (1, 0, 0) (0, 1, 0)) (d.Xy (l, 0)) =
      Frenet.curvature d.axis l * (deriv d.tilt l * Frenet.curvature d.axis l +
        d.tilt l * deriv (Frenet.curvature d.axis) l +
        Frenet.torsion d.axis l / Frenet.curvature d.axis l) := by
    rw [Xy_center hd l, inner_smul_right, inner_dXx_binormal hd l]
  have hB : inner ℝ (fderiv ℝ (fderiv ℝ d.X) (l, 0) (1, 0, 0) (0, 0, 1)) (d.Xx (l, 0)) =
      (Frenet.curvature d.axis l)⁻¹ * (-(Frenet.curvature d.axis l * Frenet.torsion d.axis l)) +
        d.tilt l * Frenet.curvature d.axis l * deriv (Frenet.curvature d.axis) l := by
    rw [Xx_center hd l, inner_add_right, inner_smul_right, inner_smul_right, inner_dXy_normal hd l,
      inner_dXy_binormal hd l]
  rw [hA, hB, norm_Xx_sq hd l, norm_Xy_sq hd l] at hc
  rw [hc]
  field_simp
  ring

end

end QS.RankDisk
