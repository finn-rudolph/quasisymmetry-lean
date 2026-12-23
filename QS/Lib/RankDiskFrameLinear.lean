module

public import QS.Statements.RankOneDisk
import QS.Lib.RankDiskFrameAxis
import QS.Lib.RankDiskFrame
import QS.Lib.RankDiskFrameJet
import QS.Lib.RankDiskAxis
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp

/-! The moving coordinates of `RankOneDisk` to first order.

In the coordinates `(x, z)` with `y = z - s x` (`RankOne.Disk.unshear`), the sheared
derivatives of the chart at the axis are `∂ₓX = X_x - s X_y = N/k` and `∂_z X = X_y = k L`
(`hasDerivAt_chart_x/z`). Hence the actual displacement `(n, v, w)` in the basis
`(N/k, kL, T)` has the degree-≤1 jets of `(x, z, 0)`, the speed `q ∘ unshear` those of `1` and
`Λ ∘ unshear` the value `I`. These are the entries of total degree ≤ 1 of
`RankOne.Disk.Reconstructed` (`shape 1 = (u, v, 0)`, `q₀ = 1`, `Λ₀ = I`): the base of its
induction on the degree. -/

@[expose] public section

namespace QS.RankDisk

open QS.RankOne Filter Topology
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

theorem jet_zero_zero (f : ℝ × ℝ → ℝ) : BoozerDisk.jet f 0 0 = f 0 := by
  simp [BoozerDisk.jet, Prod.mk_zero_zero]

theorem jet_one_zero (f : ℝ × ℝ → ℝ) : BoozerDisk.jet f 1 0 = deriv (fun u => f (u, 0)) 0 := by
  simp [BoozerDisk.jet]

theorem jet_zero_one (f : ℝ × ℝ → ℝ) : BoozerDisk.jet f 0 1 = deriv (fun v => f (0, v)) 0 := by
  simp [BoozerDisk.jet]

theorem unshear_center (l : ℝ) : d.unshear (l, 0) = 0 := by
  ext <;> simp [Disk.unshear]

theorem hasDerivAt_unshear_x (l : ℝ) :
    HasDerivAt (fun u : ℝ => d.unshear (l, (u, 0))) ((1 : ℝ), -d.tilt l) 0 := by
  show HasDerivAt (fun u : ℝ => ((u, 0 - d.tilt l * u) : ℝ × ℝ)) _ 0
  have h := (hasDerivAt_id (0 : ℝ)).prodMk
    (((hasDerivAt_id (0 : ℝ)).const_mul (d.tilt l)).const_sub (0 : ℝ))
  simpa using h

theorem hasDerivAt_unshear_z (l : ℝ) :
    HasDerivAt (fun v : ℝ => d.unshear (l, (0, v))) ((0 : ℝ), (1 : ℝ)) 0 := by
  show HasDerivAt (fun v : ℝ => (((0 : ℝ), v - d.tilt l * 0) : ℝ × ℝ)) _ 0
  have h := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
  simpa using h

section linear

variable (hd : IsStrengthDisk V B p d) (l : ℝ)
include hd

theorem hasFDerivAt_slice :
    HasFDerivAt (fun z : ℝ × ℝ => d.X (l, z))
      ((fderiv ℝ d.X (l, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) 0 :=
  (hasFDerivAt_X hd (center_mem hd l)).comp (0 : ℝ × ℝ) (hasFDerivAt_prodMk_right l (0 : ℝ × ℝ))

/-- The sheared `x`-derivative of the chart on the axis: `X_x - s X_y = N/k`. -/
theorem shear_x_center :
    fderiv ℝ d.X (l, 0) (0, 1, -d.tilt l) =
      (Frenet.curvature d.axis l)⁻¹ • Frenet.normal d.axis l := by
  have hx : fderiv ℝ d.X (l, 0) (0, 1, 0) = _ := Xx_center hd l
  have hy : fderiv ℝ d.X (l, 0) (0, 0, 1) = _ := Xy_center hd l
  rw [clm_triple, hx, hy, zero_smul, zero_add, one_smul, smul_smul, neg_mul]
  rw [neg_smul]
  abel

/-- `∂ₓ X(l, x, z - s x) = N/k` at the axis. -/
theorem hasDerivAt_chart_x :
    HasDerivAt (fun u : ℝ => d.X (l, d.unshear (l, (u, 0))))
      ((Frenet.curvature d.axis l)⁻¹ • Frenet.normal d.axis l) 0 := by
  have h := (hasFDerivAt_slice hd l).comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_unshear_x (d := d) l)
    (unshear_center (d := d) l).symm
  have e : ((fderiv ℝ d.X (l, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
      ((1 : ℝ), -d.tilt l) = (Frenet.curvature d.axis l)⁻¹ • Frenet.normal d.axis l := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    exact shear_x_center hd l
  rw [e] at h
  exact h

/-- `∂_z X(l, x, z - s x) = k L` at the axis. -/
theorem hasDerivAt_chart_z :
    HasDerivAt (fun v : ℝ => d.X (l, d.unshear (l, (0, v))))
      (Frenet.curvature d.axis l • Frenet.binormal d.axis l) 0 := by
  have h := (hasFDerivAt_slice hd l).comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_unshear_z (d := d) l)
    (by ext <;> simp [Disk.unshear])
  have e : ((fderiv ℝ d.X (l, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
      ((0 : ℝ), (1 : ℝ)) = Frenet.curvature d.axis l • Frenet.binormal d.axis l := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    exact Xy_center hd l
  rw [e] at h
  exact h

omit hd in
theorem displacement_center : d.displacement (l, 0) = 0 := by
  simp only [Disk.displacement, unshear_center (d := d) l, Disk.axis, sub_self]

theorem hasDerivAt_component_x (e : E3) :
    HasDerivAt (fun u : ℝ => inner ℝ (d.displacement (l, (u, 0))) e)
      (inner ℝ ((Frenet.curvature d.axis l)⁻¹ • Frenet.normal d.axis l) e) 0 := by
  have h := ((hasDerivAt_chart_x hd l).sub_const (d.axis l)).inner ℝ (hasDerivAt_const (0 : ℝ) e)
  rw [inner_zero_right, zero_add] at h
  exact h

theorem hasDerivAt_component_z (e : E3) :
    HasDerivAt (fun v : ℝ => inner ℝ (d.displacement (l, (0, v))) e)
      (inner ℝ (Frenet.curvature d.axis l • Frenet.binormal d.axis l) e) 0 := by
  have h := ((hasDerivAt_chart_z hd l).sub_const (d.axis l)).inner ℝ (hasDerivAt_const (0 : ℝ) e)
  rw [inner_zero_right, zero_add] at h
  exact h

/-! ### The degree-≤1 jets of the three components -/

omit hd in
theorem jet_normal_zero_zero : BoozerDisk.jet (fun z => d.normal (l, z)) 0 0 = 0 := by
  rw [jet_zero_zero]
  simp only [Disk.normal, displacement_center (d := d) l, inner_zero_left, mul_zero]

omit hd in
theorem jet_binormal_zero_zero : BoozerDisk.jet (fun z => d.binormal (l, z)) 0 0 = 0 := by
  rw [jet_zero_zero]
  simp only [Disk.binormal, displacement_center (d := d) l, inner_zero_left, zero_div]

omit hd in
theorem jet_tangent_zero_zero : BoozerDisk.jet (fun z => d.tangent (l, z)) 0 0 = 0 := by
  rw [jet_zero_zero]
  simp only [Disk.tangent, displacement_center (d := d) l, inner_zero_left]

theorem jet_normal_one_zero : BoozerDisk.jet (fun z => d.normal (l, z)) 1 0 = 1 := by
  have hk := (hd.curvature_pos l).ne'
  rw [jet_one_zero]
  have h := (hasDerivAt_component_x hd l (Frenet.normal d.axis l)).const_mul
    (Frenet.curvature d.axis l)
  simp only [Disk.normal]
  rw [h.deriv, inner_smul_left, real_inner_self_eq_norm_sq, Frame.norm_normal hd.curvature_pos l]
  simp only [RCLike.conj_to_real, one_pow, mul_one]
  exact mul_inv_cancel₀ hk

theorem jet_normal_zero_one : BoozerDisk.jet (fun z => d.normal (l, z)) 0 1 = 0 := by
  rw [jet_zero_one]
  have h := (hasDerivAt_component_z hd l (Frenet.normal d.axis l)).const_mul
    (Frenet.curvature d.axis l)
  simp only [Disk.normal]
  rw [h.deriv, inner_smul_left, real_inner_comm, Frame.inner_normal_binormal]
  simp

theorem jet_binormal_one_zero : BoozerDisk.jet (fun z => d.binormal (l, z)) 1 0 = 0 := by
  rw [jet_one_zero]
  have h := (hasDerivAt_component_x hd l (Frenet.binormal d.axis l)).div_const
    (Frenet.curvature d.axis l)
  simp only [Disk.binormal]
  rw [h.deriv, inner_smul_left, Frame.inner_normal_binormal]
  simp

theorem jet_binormal_zero_one : BoozerDisk.jet (fun z => d.binormal (l, z)) 0 1 = 1 := by
  have hk := (hd.curvature_pos l).ne'
  rw [jet_zero_one]
  have h := (hasDerivAt_component_z hd l (Frenet.binormal d.axis l)).div_const
    (Frenet.curvature d.axis l)
  simp only [Disk.binormal]
  rw [h.deriv, inner_smul_left, real_inner_self_eq_norm_sq,
    Frame.norm_binormal hd.smooth_axis hd.unit_speed hd.curvature_pos l]
  simp only [RCLike.conj_to_real, one_pow, mul_one]
  exact div_self hk

theorem jet_tangent_one_zero : BoozerDisk.jet (fun z => d.tangent (l, z)) 1 0 = 0 := by
  rw [jet_one_zero]
  have h := hasDerivAt_component_x hd l (deriv d.axis l)
  simp only [Disk.tangent]
  rw [h.deriv, inner_smul_left, real_inner_comm,
    Frame.inner_tangent_normal hd.smooth_axis hd.unit_speed hd.curvature_pos l]
  simp

theorem jet_tangent_zero_one : BoozerDisk.jet (fun z => d.tangent (l, z)) 0 1 = 0 := by
  rw [jet_zero_one]
  have h := hasDerivAt_component_z hd l (deriv d.axis l)
  simp only [Disk.tangent]
  rw [h.deriv, inner_smul_left, real_inner_comm, Frame.inner_tangent_binormal]
  simp

/-! ### The speed and the multiplier -/

theorem jet_speed_zero_zero :
    BoozerDisk.jet (fun z => (d.q ∘ d.unshear) (l, z)) 0 0 = 1 := by
  rw [jet_zero_zero, Function.comp_apply, unshear_center (d := d) l]
  exact speed_center hd

theorem hasFDerivAt_speed_center : HasFDerivAt d.q (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
  have h := Frame.hasFDerivAt_of_mem (base_isOpen d) hd.speed_smooth (zero_mem_base' hd)
  rwa [fderiv_speed_center hd] at h

theorem jet_speed_one_zero :
    BoozerDisk.jet (fun z => (d.q ∘ d.unshear) (l, z)) 1 0 = 0 := by
  rw [jet_one_zero]
  have h := (hasFDerivAt_speed_center hd).comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_unshear_x (d := d) l) (unshear_center (d := d) l).symm
  rw [zero_apply] at h
  exact h.deriv

theorem jet_speed_zero_one :
    BoozerDisk.jet (fun z => (d.q ∘ d.unshear) (l, z)) 0 1 = 0 := by
  rw [jet_zero_one]
  have h := (hasFDerivAt_speed_center hd).comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_unshear_z (d := d) l) (by ext <;> simp [Disk.unshear])
  rw [zero_apply] at h
  exact h.deriv

omit hd in
theorem jet_lambda_zero_zero :
    BoozerDisk.jet (fun z => (d.Λ ∘ d.unshear) (l, z)) 0 0 = d.Λ 0 := by
  rw [jet_zero_zero, Function.comp_apply, unshear_center (d := d) l]

end linear

end QS.RankDisk
