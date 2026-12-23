module

public import QS.Defs.RotationMatch
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import QS.Lib.FrenetCross
import QS.Lib.FrenetPlanar
import QS.Lib.Vector3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-! Elementary geometry of a circle `Γ` of center `o`, unit normal `n` and radius `r`.

* `CoreFormal.circ o n x t`: the rotation of `x` by the angle `t` about the axis `(o, n)`,
  written for points of the plane through `o` orthogonal to `n`. It stays on `Γ` and has
  velocity `rotationField o n` (`circ_mem`, `hasDerivAt_circ`).
* `CoreFormal.frame_expand`, `CoreFormal.trace_circle_frame`: the orthogonal frame
  `x − o`, `n × (x − o)`, `n` at a point of `Γ`, and the trace of a linear map in it. -/

namespace QS

namespace CoreFormal

/-- The point at angle `t` on the circle through `x` about the axis `(o, n)`. -/
@[expose] public noncomputable def circ (o n x : E3) (t : ℝ) : E3 :=
  o + Real.cos t • (x - o) + Real.sin t • cross n (x - o)

public theorem circ_zero (o n x : E3) : circ o n x 0 = x := by
  simp [circ]

public theorem perp_of_mem {Γ : Set E3} {o n : E3} {r : ℝ} (hΓ : IsAxisCircle Γ o n r)
    {x : E3} (hx : x ∈ Γ) : inner ℝ (x - o) n = 0 := by
  rw [hΓ.2.2] at hx
  exact hx.1

public theorem norm_of_mem {Γ : Set E3} {o n : E3} {r : ℝ} (hΓ : IsAxisCircle Γ o n r)
    {x : E3} (hx : x ∈ Γ) : ‖x - o‖ = r := by
  rw [hΓ.2.2] at hx
  exact hx.2

/-- `n × (n × (x − o)) = −(x − o)` in the plane of the circle. -/
public theorem cross_rotationField {o n x : E3} (hn : ‖n‖ = 1) (hx : inner ℝ (x - o) n = 0) :
    cross n (rotationField o n x) = -(x - o) :=
  cross_cross_of_perp hn hx

public theorem circ_sub (o n x : E3) (t : ℝ) :
    circ o n x t - o = Real.cos t • (x - o) + Real.sin t • cross n (x - o) := by
  rw [circ, add_assoc, add_sub_cancel_left]

public theorem circ_mem {Γ : Set E3} {o n : E3} {r : ℝ} (hΓ : IsAxisCircle Γ o n r)
    {x : E3} (hx : x ∈ Γ) (t : ℝ) : circ o n x t ∈ Γ := by
  have hp := perp_of_mem hΓ hx
  have hr := norm_of_mem hΓ hx
  have hc : ‖cross n (x - o)‖ = ‖x - o‖ := norm_cross_of_perp hΓ.1 hp
  have h0 : inner ℝ (x - o) (cross n (x - o)) = 0 := inner_cross_perp_left n (x - o)
  rw [hΓ.2.2]
  refine ⟨?_, ?_⟩
  · rw [circ_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hp,
      inner_cross_self_left]
    ring
  · rw [circ_sub]
    have hsq : ‖Real.cos t • (x - o) + Real.sin t • cross n (x - o)‖ ^ 2 = r ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h0,
        hc, hr, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have := Real.cos_sq_add_sin_sq t
      linear_combination r ^ 2 * this
    exact (sq_eq_sq₀ (norm_nonneg _) hΓ.2.1.le).mp hsq

/-- The circle is an integral curve of the unit rotation. -/
public theorem hasDerivAt_circ {o n x : E3} (hn : ‖n‖ = 1) (hx : inner ℝ (x - o) n = 0)
    (t : ℝ) : HasDerivAt (circ o n x) (rotationField o n (circ o n x t)) t := by
  have h1 : HasDerivAt (fun t => Real.cos t • (x - o)) (-Real.sin t • (x - o)) t :=
    (Real.hasDerivAt_cos t).smul_const (x - o)
  have h2 : HasDerivAt (fun t => Real.sin t • cross n (x - o)) (Real.cos t • cross n (x - o)) t :=
    (Real.hasDerivAt_sin t).smul_const _
  have h3 := (h1.add h2).const_add o
  have hfun : circ o n x = fun t => o + (Real.cos t • (x - o) + Real.sin t • cross n (x - o)) := by
    funext s
    rw [circ, add_assoc]
  rw [hfun]
  convert h3 using 1
  rw [rotationField, ← hfun, circ_sub, cross_add_right', cross_smul_right', cross_smul_right',
    cross_cross_of_perp hn hx]
  module

public theorem hasDerivAt_circ_zero {o n x : E3} (hn : ‖n‖ = 1) (hx : inner ℝ (x - o) n = 0) :
    HasDerivAt (circ o n x) (rotationField o n x) 0 := by
  have h := hasDerivAt_circ hn hx 0
  rwa [circ_zero] at h

/-- The frame at a point of the circle: radial, tangent and normal. -/
public theorem frame_expand {Γ : Set E3} {o n : E3} {r : ℝ} (hΓ : IsAxisCircle Γ o n r)
    {x : E3} (hx : x ∈ Γ) (w : E3) :
    w = (inner ℝ (x - o) w / r ^ 2) • (x - o) +
      (inner ℝ (rotationField o n x) w / r ^ 2) • rotationField o n x + inner ℝ n w • n := by
  have hr : r ≠ 0 := hΓ.2.1.ne'
  have hT : ‖r⁻¹ • (x - o)‖ = 1 := by
    rw [norm_smul, norm_of_mem hΓ hx, norm_inv, Real.norm_of_nonneg hΓ.2.1.le,
      inv_mul_cancel₀ hr]
  have hTN : inner ℝ (r⁻¹ • (x - o)) n = 0 := by
    rw [real_inner_smul_left, perp_of_mem hΓ hx, mul_zero]
  have h := eq_frame_sum hT hΓ.1 hTN w
  have hc : cross (r⁻¹ • (x - o)) n = -(r⁻¹ • rotationField o n x) := by
    rw [cross_smul_left', rotationField, cross_swap (x - o) n, smul_neg]
  rw [hc] at h
  refine h.trans ?_
  simp only [inner_neg_right, real_inner_smul_right, real_inner_comm w]
  field_simp
  module

/-- The trace of a linear map in an orthonormal frame. -/
public theorem trace_frame (L : E3 →L[ℝ] E3) {T N : E3} (hT : ‖T‖ = 1) (hN : ‖N‖ = 1)
    (hTN : inner ℝ T N = 0) :
    ∑ i : Fin 3, L (EuclideanSpace.single i 1) i =
      inner ℝ T (L T) + inner ℝ N (L N) + inner ℝ (cross T N) (L (cross T N)) := by
  have key : ∀ i : Fin 3, L (EuclideanSpace.single i 1) i =
      T i * (L T) i + N i * (L N) i + (cross T N) i * (L (cross T N)) i := by
    intro i
    have h := eq_frame_sum hT hN hTN (EuclideanSpace.single i 1)
    conv_lhs => rw [h]
    simp [EuclideanSpace.inner_single_left]
  simp only [Fin.sum_univ_three, key, inner_eq_sum3]
  ring

/-- The trace in the frame of the circle. -/
public theorem trace_circle_frame {Γ : Set E3} {o n : E3} {r : ℝ} (hΓ : IsAxisCircle Γ o n r)
    {x : E3} (hx : x ∈ Γ) (L : E3 →L[ℝ] E3) :
    ∑ i : Fin 3, L (EuclideanSpace.single i 1) i =
      (inner ℝ (x - o) (L (x - o)) + inner ℝ (rotationField o n x) (L (rotationField o n x))) /
        r ^ 2 + inner ℝ n (L n) := by
  have hr : r ≠ 0 := hΓ.2.1.ne'
  have hT : ‖r⁻¹ • (x - o)‖ = 1 := by
    rw [norm_smul, norm_of_mem hΓ hx, norm_inv, Real.norm_of_nonneg hΓ.2.1.le,
      inv_mul_cancel₀ hr]
  have hTN : inner ℝ (r⁻¹ • (x - o)) n = 0 := by
    rw [real_inner_smul_left, perp_of_mem hΓ hx, mul_zero]
  have hc : cross (r⁻¹ • (x - o)) n = -(r⁻¹ • rotationField o n x) := by
    rw [cross_smul_left', rotationField, cross_swap (x - o) n, smul_neg]
  rw [trace_frame L hT hΓ.1 hTN, hc]
  simp only [map_neg, map_smul, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right]
  field_simp
  ring

end CoreFormal

end QS
