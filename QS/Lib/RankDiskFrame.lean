module

public import QS.Defs.Frenet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import QS.Lib.RankDiskFrenet
import QS.Lib.FrenetFrame
import QS.Lib.FrenetCross
import QS.Lib.FrenetPlanar
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! The Frenet–Serret equations `T' = kN`, `N' = -kT + τL`, `L' = -τN` for a smooth unit-speed
curve with positive, possibly varying, curvature, in the conventions of `QS/Defs/Frenet.lean`;
the orthonormality of the frame `(T, N, L)`, the expansion of a vector in it and the cross
products.

The constant-curvature versions are `QS.HasConstantFrenetData.*` (`QS/Lib/FrenetFrame.lean`). -/

public section

namespace QS.RankDisk.Frame

open QS
open scoped ContDiff

variable {γ : ℝ → E3}

theorem binormal_eq (l : ℝ) :
    Frenet.binormal γ l = cross (deriv γ l) (Frenet.normal γ l) := rfl

theorem torsion_eq (l : ℝ) :
    Frenet.torsion γ l = inner ℝ (deriv (Frenet.normal γ) l) (Frenet.binormal γ l) := rfl

theorem inner_normal_binormal (l : ℝ) :
    inner ℝ (Frenet.normal γ l) (Frenet.binormal γ l) = 0 :=
  inner_cross_perp_left _ _

theorem inner_tangent_binormal (l : ℝ) :
    inner ℝ (deriv γ l) (Frenet.binormal γ l) = 0 := by
  rw [real_inner_comm]
  exact inner_cross_self_left _ _

section curve

variable (hγ : ContDiff ℝ ∞ γ) (hu : ∀ l, ‖deriv γ l‖ = 1) (hk : ∀ l, 0 < Frenet.curvature γ l)

include hk in
/-- `T' = k N`. -/
theorem deriv_tangent (l : ℝ) :
    deriv (deriv γ) l = Frenet.curvature γ l • Frenet.normal γ l := by
  simp only [Frenet.normal, smul_smul, mul_inv_cancel₀ (hk l).ne', one_smul]

include hγ hk in
theorem hasDerivAt_tangent (l : ℝ) :
    HasDerivAt (deriv γ) (Frenet.curvature γ l • Frenet.normal γ l) l := by
  rw [← deriv_tangent hk]
  exact (((hγ.iterate_deriv 1).differentiable (by simp)) l).hasDerivAt

include hk in
theorem norm_normal (l : ℝ) : ‖Frenet.normal γ l‖ = 1 := by
  rw [Frenet.normal, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hk l)]
  exact inv_mul_cancel₀ (hk l).ne'

include hγ hu hk in
theorem inner_tangent_normal (l : ℝ) : inner ℝ (deriv γ l) (Frenet.normal γ l) = 0 := by
  have h1 := inner_eq_zero_of_norm_const (hasDerivAt_tangent hγ hk l) hu
  rw [inner_smul_right] at h1
  exact (mul_eq_zero.mp h1).resolve_left (hk l).ne'

include hγ hu hk in
theorem norm_binormal (l : ℝ) : ‖Frenet.binormal γ l‖ = 1 := by
  rw [binormal_eq, norm_cross_of_perp (hu l), norm_normal hk l]
  rw [real_inner_comm]
  exact inner_tangent_normal hγ hu hk l

include hγ hu hk in
/-- Every vector is the sum of its components in the frame `(T, N, L)`. -/
theorem frame_sum (l : ℝ) (v : E3) :
    v = inner ℝ v (deriv γ l) • deriv γ l + inner ℝ v (Frenet.normal γ l) • Frenet.normal γ l +
      inner ℝ v (Frenet.binormal γ l) • Frenet.binormal γ l :=
  eq_frame_sum (hu l) (norm_normal hk l) (inner_tangent_normal hγ hu hk l) v

include hγ hk in
theorem hasDerivAt_normal_deriv (l : ℝ) :
    HasDerivAt (Frenet.normal γ) (deriv (Frenet.normal γ) l) l :=
  (((normal_contDiff hγ hk).differentiable (by simp)) l).hasDerivAt

include hγ hu hk in
/-- `N' = -k T + τ L`. -/
theorem deriv_normal (l : ℝ) :
    deriv (Frenet.normal γ) l =
      (-Frenet.curvature γ l) • deriv γ l + Frenet.torsion γ l • Frenet.binormal γ l := by
  have hN := hasDerivAt_normal_deriv hγ hk l
  have hdec := frame_sum hγ hu hk l (deriv (Frenet.normal γ) l)
  have h1 := inner_deriv_sum_eq_zero (hasDerivAt_tangent hγ hk l) hN
    (inner_tangent_normal hγ hu hk)
  rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_normal hk l] at h1
  have h2 := inner_eq_zero_of_norm_const hN (norm_normal hk)
  have hA : inner ℝ (deriv (Frenet.normal γ) l) (deriv γ l) = -Frenet.curvature γ l := by
    rw [real_inner_comm]
    simp at h1
    linarith
  have hB : inner ℝ (deriv (Frenet.normal γ) l) (Frenet.normal γ l) = 0 := by
    rw [real_inner_comm]
    exact h2
  rw [hdec, hA, hB, zero_smul, add_zero]
  rfl

include hγ hu hk in
theorem hasDerivAt_normal (l : ℝ) :
    HasDerivAt (Frenet.normal γ)
      ((-Frenet.curvature γ l) • deriv γ l + Frenet.torsion γ l • Frenet.binormal γ l) l := by
  rw [← deriv_normal hγ hu hk l]
  exact hasDerivAt_normal_deriv hγ hk l

include hγ hu hk in
/-- `L' = -τ N`. -/
theorem hasDerivAt_binormal (l : ℝ) :
    HasDerivAt (Frenet.binormal γ) ((-Frenet.torsion γ l) • Frenet.normal γ l) l := by
  have H := hasDerivAt_cross (hasDerivAt_tangent hγ hk l) (hasDerivAt_normal hγ hu hk l)
  show HasDerivAt (fun s => cross (deriv γ s) (Frenet.normal γ s)) _ l
  convert H using 1
  have hT : inner ℝ (deriv γ l) (deriv γ l) = 1 := by
    rw [real_inner_self_eq_norm_sq, hu l, one_pow]
  rw [cross_add_right', cross_smul_right', cross_smul_right', cross_smul_left', cross_self_eq_zero,
    cross_self_eq_zero, binormal_eq, cross_cross_eq, inner_tangent_normal hγ hu hk l, hT]
  simp

include hγ hu hk in
/-- `L × T = N`. -/
theorem cross_binormal_tangent (l : ℝ) :
    cross (Frenet.binormal γ l) (deriv γ l) = Frenet.normal γ l := by
  rw [binormal_eq, cross_cross_eq_left]
  have hT : inner ℝ (deriv γ l) (deriv γ l) = 1 := by
    rw [real_inner_self_eq_norm_sq, hu l, one_pow]
  rw [hT, real_inner_comm (deriv γ l) (Frenet.normal γ l), inner_tangent_normal hγ hu hk l]
  simp

end curve

end QS.RankDisk.Frame
