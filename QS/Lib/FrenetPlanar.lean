module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Module

/-! Planar rotation about a unit axis in `E3`: the rotation ODE, the circle it traces and the tangent
direction of a curve on such a circle. Used by `ClosedFrenetCircle`
(`statements/ClosedFrenetCircle.md`). -/

public section

namespace QS

/-- If `⟨f, g⟩` is constant, the derivative of the pairing vanishes. -/
theorem inner_deriv_sum_eq_zero {f g : ℝ → E3} {f' g' : E3} {s c : ℝ} (hf : HasDerivAt f f' s)
    (hg : HasDerivAt g g' s) (hc : ∀ t, inner ℝ (f t) (g t) = c) :
    inner ℝ (f s) g' + inner ℝ f' (g s) = 0 := by
  have H := hf.inner ℝ hg
  have hfun : (fun t => inner ℝ (f t) (g t)) = fun _ => c := funext hc
  rw [hfun] at H
  exact H.unique (hasDerivAt_const s c)

/-- A curve of constant norm is orthogonal to its velocity. -/
theorem inner_eq_zero_of_norm_const {f : ℝ → E3} {f' : E3} {s c : ℝ} (hf : HasDerivAt f f' s)
    (hc : ∀ t, ‖f t‖ = c) : inner ℝ (f s) f' = 0 := by
  have h := inner_deriv_sum_eq_zero hf hf (c := c ^ 2) fun t => by
    rw [real_inner_self_eq_norm_sq, hc]
  have := real_inner_comm f' (f s)
  linarith

theorem norm_cross_of_perp {e y : E3} (he : ‖e‖ = 1) (hy : inner ℝ y e = 0) :
    ‖cross e y‖ = ‖y‖ := by
  have h := norm_cross_sq_eq e y
  rw [he, real_inner_comm, hy] at h
  have h' : ‖cross e y‖ ^ 2 = ‖y‖ ^ 2 := by rw [h]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

theorem cross_cross_of_perp {e y : E3} (he : ‖e‖ = 1) (hy : inner ℝ y e = 0) :
    cross e (cross e y) = -y := by
  rw [cross_cross_eq, real_inner_comm, hy, real_inner_self_eq_norm_sq, he]
  simp

theorem inner_cross_perp_left (e y : E3) : inner ℝ y (cross e y) = 0 := by
  rw [real_inner_comm]
  exact inner_cross_self_right e y

/-- Solutions of `y' = ω e × y` starting in the plane orthogonal to the unit vector `e` rotate. -/
theorem eq_of_rotation_ode {y : ℝ → E3} {e : E3} {ω : ℝ} (he : ‖e‖ = 1)
    (h0 : inner ℝ (y 0) e = 0) (hy : ∀ v, HasDerivAt y (ω • cross e (y v)) v) (v : ℝ) :
    y v = Real.cos (ω * v) • y 0 + Real.sin (ω * v) • cross e (y 0) := by
  set a := y 0 with ha
  set b := cross e a with hb
  have heb : cross e b = -a := cross_cross_of_perp he h0
  let z : ℝ → E3 := fun t => Real.cos (ω * t) • a + Real.sin (ω * t) • b
  have hz : ∀ t, HasDerivAt z (ω • cross e (z t)) t := by
    intro t
    have hl : HasDerivAt (fun t => ω * t) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h := (hl.cos.smul_const a).add (hl.sin.smul_const b)
    convert h using 1
    simp only [z, cross_add_right', cross_smul_right', heb]
    module
  let w : ℝ → E3 := fun t => y t - z t
  have hw : ∀ t, HasDerivAt w (ω • cross e (w t)) t := by
    intro t
    have h := (hy t).sub (hz t)
    convert h using 1
    simp only [w, cross_sub_right', smul_sub]
  have hD : ∀ t, HasDerivAt (fun t => inner ℝ (w t) (w t)) 0 t := by
    intro t
    have h := (hw t).inner ℝ (hw t)
    convert h using 1
    rw [inner_smul_right, inner_smul_left, inner_cross_perp_left, real_inner_comm,
      inner_cross_perp_left]
    simp
  have hconst := is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt)
    (fun t => (hD t).deriv) v 0
  have hw0 : w 0 = 0 := by simp [w, z, ha]
  simp only [hw0, inner_zero_left] at hconst
  have := sub_eq_zero.mp (inner_self_eq_zero.mp hconst)
  exact this

/-- Every point of the unit circle in the plane is `(cos θ, sin θ)`. -/
theorem exists_cos_sin_eq {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = p ∧ Real.sin θ = q := by
  set z : ℂ := ⟨p, q⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [show p * p + q * q = 1 by linarith [h]]
    simp
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    exact zero_ne_one hz
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [Complex.cos_arg hz0, hz]
    simp [z]
  · rw [Complex.sin_arg, hz]
    simp [z]

/-- The rotation of `a` about `e` covers the whole circle of radius `‖a‖` in the plane `e⊥`. -/
theorem exists_angle_of_mem_circle {a e x : E3} (he : ‖e‖ = 1) (hae : inner ℝ a e = 0)
    (hx : inner ℝ x e = 0) (hxa : ‖x‖ = ‖a‖) :
    ∃ θ : ℝ, x = Real.cos θ • a + Real.sin θ • cross e a := by
  by_cases ha : a = 0
  · subst ha
    rw [norm_zero, norm_eq_zero] at hxa
    exact ⟨0, by simp [hxa]⟩
  have hR : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set R := ‖a‖ with hRdef
  set T : E3 := R⁻¹ • a with hT
  set N : E3 := R⁻¹ • cross e a with hN
  have hTn : ‖T‖ = 1 := by
    rw [hT, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hR.ne']
  have hNn : ‖N‖ = 1 := by
    rw [hN, norm_smul, norm_inv, norm_norm, norm_cross_of_perp he hae, inv_mul_cancel₀ hR.ne']
  have hTN : inner ℝ T N = 0 := by
    rw [hT, hN, inner_smul_left, inner_smul_right, inner_cross_perp_left]
    simp
  have hcross : cross T N = e := by
    rw [hT, hN, cross_smul_left', cross_smul_right', cross_cross_eq, hae,
      real_inner_self_eq_norm_sq]
    rw [smul_smul, zero_smul, sub_zero, smul_smul]
    rw [← hRdef]
    field_simp
    simp
  clear_value T N
  have hdec := eq_frame_sum hTn hNn hTN x
  rw [hcross, hx, zero_smul, add_zero] at hdec
  set p := inner ℝ x T
  set q := inner ℝ x N
  have hpq : p ^ 2 + q ^ 2 = R ^ 2 := by
    have h1 : inner ℝ x (p • T + q • N) = p * p + q * q := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [← hdec, real_inner_self_eq_norm_sq, hxa] at h1
    rw [h1]
    ring
  obtain ⟨θ, hc, hs⟩ := exists_cos_sin_eq (p := p / R) (q := q / R) (by
    rw [div_pow, div_pow, ← add_div, hpq]
    exact div_self (pow_ne_zero 2 hR.ne'))
  refine ⟨θ, ?_⟩
  rw [hc, hs]
  conv_lhs => rw [hdec]
  rw [hT, hN, smul_smul, smul_smul]
  congr 2

/-- A rotated point returns to its start only for angles with cosine one. -/
theorem cos_eq_one_of_rotation_eq {a e : E3} (ha : a ≠ 0) {θ : ℝ}
    (h : Real.cos θ • a + Real.sin θ • cross e a = a) : Real.cos θ = 1 := by
  have h1 := congrArg (fun x => inner ℝ x a) h
  simp only [inner_add_left, inner_smul_left, inner_cross_self_right, real_inner_self_eq_norm_sq] at h1
  have hpos : 0 < ‖a‖ ^ 2 := by positivity
  simp at h1
  nlinarith [h1]

theorem rotation_eq_of_cos_eq_one {a b : E3} {θ : ℝ} (h : Real.cos θ = 1) :
    Real.cos θ • a + Real.sin θ • b = a := by
  have hs : Real.sin θ = 0 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [h] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  rw [h, hs]
  simp

/-- A vector orthogonal to `y` and to the unit `e ⊥ y` is a multiple of `e × y`. -/
theorem eq_smul_cross_of_perp {e y w : E3} (he : ‖e‖ = 1) (hye : inner ℝ y e = 0) (hy : y ≠ 0)
    (hwy : inner ℝ w y = 0) (hwe : inner ℝ w e = 0) :
    w = ((‖y‖ ^ 2)⁻¹ * inner ℝ w (cross e y)) • cross e y := by
  have hR : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set R := ‖y‖ with hRdef
  set T : E3 := R⁻¹ • y with hT
  set N : E3 := R⁻¹ • cross e y with hN
  have hTn : ‖T‖ = 1 := by
    rw [hT, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hR.ne']
  have hNn : ‖N‖ = 1 := by
    rw [hN, norm_smul, norm_inv, norm_norm, norm_cross_of_perp he hye, inv_mul_cancel₀ hR.ne']
  have hTN : inner ℝ T N = 0 := by
    rw [hT, hN, inner_smul_left, inner_smul_right, inner_cross_perp_left]
    simp
  have hcross : cross T N = e := by
    rw [hT, hN, cross_smul_left', cross_smul_right', cross_cross_eq, hye,
      real_inner_self_eq_norm_sq]
    rw [smul_smul, zero_smul, sub_zero, smul_smul]
    rw [← hRdef]
    field_simp
    simp
  clear_value T N
  have hdec := eq_frame_sum hTn hNn hTN w
  rw [hcross, hwe, zero_smul, add_zero, hT, inner_smul_right, hwy, mul_zero, zero_smul,
    zero_add] at hdec
  conv_lhs => rw [hdec]
  rw [hN, inner_smul_right, smul_smul]
  congr 1
  field_simp

end QS
