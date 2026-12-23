module

public import QS.Proofs.ZeroJoinEstimates
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.PropagateFlow
import QS.Proofs.ZeroJoinSlab
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Primitive variation along one or two rotation orbits. -/

public section

namespace QS

open Set Real

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

namespace OrbitAverage

/-- Along the rotation orbit, `d/du Ψ(T_u x) = -⟨∇Ψ, K - R⟩(T_u x)`, as `∇Ψ = B × K ⊥ K`. -/
theorem hasDerivAt_rotate (hV : IsOpen V) (he : ‖e‖ = 1) (hP : IsActionPrimitive V B K Ψ)
    {x : E3} {u : ℝ} (hu : rotatePoint o e u x ∈ V) :
    HasDerivAt (fun t => Ψ (rotatePoint o e t x))
      (-inner ℝ (gradient Ψ (rotatePoint o e u x))
        ((K - rotationField o e) (rotatePoint o e u x))) u := by
  set y := rotatePoint o e u x
  have hΨd : DifferentiableAt ℝ Ψ y :=
    (hP.smooth.contDiffAt (hV.mem_nhds hu)).differentiableAt (by simp)
  have hc := hΨd.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_rotatePoint he x u)
  refine hc.congr_deriv ?_
  have hK : inner ℝ (gradient Ψ y) (K y) = 0 := by
    rw [hP.gradient_eq y hu]; exact inner_cross_self_right _ _
  rw [fderiv_eq_inner_gradient, Pi.sub_apply, inner_sub_right, hK]
  ring

/-- `Ψ - ψ̄` has small variation when `⟨∇Ψ, K - R⟩` varies by at most `L |x - y|` between
corresponding points of the two orbits (`abs_sub_orbitMean_sub_le`). -/
theorem abs_sub_orbitMean_sub_le (hV : IsOpen V) (he : ‖e‖ = 1)
    (hP : IsActionPrimitive V B K Ψ) {x y : E3}
    (hx : ∀ u, rotatePoint o e u x ∈ V) (hy : ∀ u, rotatePoint o e u y ∈ V) {L : ℝ}
    (hL : ∀ t, |inner ℝ (gradient Ψ (rotatePoint o e t x))
        ((K - rotationField o e) (rotatePoint o e t x)) -
      inner ℝ (gradient Ψ (rotatePoint o e t y))
        ((K - rotationField o e) (rotatePoint o e t y))| ≤ L * ‖x - y‖) :
    |(Ψ x - orbitMean o e Ψ x) - (Ψ y - orbitMean o e Ψ y)| ≤ 2 * π * (L * ‖x - y‖) := by
  set D := fun z u => Ψ (rotatePoint o e u z) - Ψ z with hD
  have hdx := fun u => hasDerivAt_rotate hV he hP (hx u)
  have hdy := fun u => hasDerivAt_rotate hV he hP (hy u)
  have hLy : 0 ≤ L * ‖x - y‖ := (abs_nonneg _).trans (hL 0)
  have hseg : ∀ u ∈ Icc 0 (2 * π), ‖D x u - D y u‖ ≤ L * ‖x - y‖ * (2 * π) := by
    intro u hu
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 2 * π)
      (f := fun t => Ψ (rotatePoint o e t x) - Ψ (rotatePoint o e t y)) (C := L * ‖x - y‖)
      (fun t _ => ((hdx t).sub (hdy t)).hasDerivWithinAt)
      (fun t _ => by rw [Real.norm_eq_abs, neg_sub_neg, abs_sub_comm]; exact hL t) u hu
    simp only [rotatePoint_zero] at hmv
    have e1 : D x u - D y u =
        Ψ (rotatePoint o e u x) - Ψ (rotatePoint o e u y) - (Ψ x - Ψ y) := by
      simp only [hD]; ring
    rw [e1]
    exact hmv.trans (mul_le_mul_of_nonneg_left (by linarith [hu.1, hu.2]) hLy)
  have hcx : Continuous fun t => Ψ (rotatePoint o e t x) :=
    continuous_iff_continuousAt.2 fun t => (hdx t).continuousAt
  have hcy : Continuous fun t => Ψ (rotatePoint o e t y) :=
    continuous_iff_continuousAt.2 fun t => (hdy t).continuousAt
  have hmean : ∀ z, Continuous (fun t => Ψ (rotatePoint o e t z)) →
      Ψ z - orbitMean o e Ψ z = -((2 * π)⁻¹ * ∫ u in (0 : ℝ)..2 * π, D z u) := by
    intro z hc
    simp only [hD]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, orbitMean, smul_eq_mul, sub_zero, mul_sub,
      ← mul_assoc (2 * π)⁻¹ (2 * π), inv_mul_cancel₀ two_pi_pos.ne', one_mul]
    ring
  have hix : IntervalIntegrable (fun u => D x u) MeasureTheory.volume 0 (2 * π) :=
    (hcx.sub continuous_const).intervalIntegrable _ _
  have hiy : IntervalIntegrable (fun u => D y u) MeasureTheory.volume 0 (2 * π) :=
    (hcy.sub continuous_const).intervalIntegrable _ _
  rw [hmean x hcx, hmean y hcy, ← neg_sub', abs_neg, ← mul_sub,
    ← intervalIntegral.integral_sub hix hiy, abs_mul, abs_of_pos (inv_pos.2 two_pi_pos)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (C := L * ‖x - y‖ * (2 * π)) (f := fun u => D x u - D y u) fun u hu => by
      rw [uIoc_of_le two_pi_pos.le] at hu
      exact hseg u (Ioc_subset_Icc_self hu)
  rw [sub_zero, abs_of_pos two_pi_pos, Real.norm_eq_abs] at hint
  calc (2 * π)⁻¹ * |∫ u in (0 : ℝ)..2 * π, (D x u - D y u)|
      ≤ (2 * π)⁻¹ * (L * ‖x - y‖ * (2 * π) * (2 * π)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.2 two_pi_pos.le)
    _ = 2 * π * (L * ‖x - y‖) := by field_simp

end OrbitAverage

/-- **`|Ψ - ψ| ≤ 2π G F`** with `G` bounding `|∇Ψ|` and `F` bounding `|v|` on the orbit. -/
theorem JoinSetting.abs_sub_orbitMean_le (h : JoinSetting V B p s I Φ K Ψ A a o e t₀)
    {x : E3} (horb : ∀ u, rotatePoint o e u x ∈ V) {G F : ℝ}
    (hG : ∀ u, ‖gradient Ψ (rotatePoint o e u x)‖ ≤ G)
    (hF : ∀ u, ‖(K - rotationField o e) (rotatePoint o e u x)‖ ≤ F) :
    |Ψ x - orbitMean o e Ψ x| ≤ 2 * π * (G * F) := by
  have hd := fun u => OrbitAverage.hasDerivAt_rotate h.band.label.isOpen h.unit h.action.primitive (horb u)
  have hbound : ∀ u, ‖-inner ℝ (gradient Ψ (rotatePoint o e u x))
      ((K - rotationField o e) (rotatePoint o e u x))‖ ≤ G * F := by
    intro u
    rw [norm_neg, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hG u) (hF u) (norm_nonneg _) ((norm_nonneg _).trans (hG u)))
  have hGF : 0 ≤ G * F := (norm_nonneg _).trans (hbound 0)
  -- `|Ψ(T_u x) - Ψ(x)| ≤ G F u` on `[0, 2π]`
  have hseg : ∀ u ∈ Icc 0 (2 * π), ‖Ψ (rotatePoint o e u x) - Ψ x‖ ≤ G * F * (2 * π) := by
    intro u hu
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 2 * π)
      (f := fun t => Ψ (rotatePoint o e t x)) (C := G * F)
      (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hbound t) u hu
    simp only [rotatePoint_zero] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (by linarith [hu.1, hu.2]) hGF)
  have hcont : Continuous fun t => Ψ (rotatePoint o e t x) :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hmean : Ψ x - orbitMean o e Ψ x =
      (2 * π)⁻¹ * ∫ u in (0 : ℝ)..2 * π, (Ψ x - Ψ (rotatePoint o e u x)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_const, orbitMean, smul_eq_mul, sub_zero, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ two_pi_pos.ne', one_mul]
  rw [hmean, abs_mul, abs_of_pos (inv_pos.2 two_pi_pos)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (C := G * F * (2 * π)) (f := fun u => Ψ x - Ψ (rotatePoint o e u x)) fun u hu => by
      rw [uIoc_of_le two_pi_pos.le] at hu
      rw [norm_sub_rev]
      exact hseg u (Ioc_subset_Icc_self hu)
  rw [sub_zero, abs_of_pos two_pi_pos, Real.norm_eq_abs] at hint
  calc (2 * π)⁻¹ * |∫ u in (0 : ℝ)..2 * π, (Ψ x - Ψ (rotatePoint o e u x))|
      ≤ (2 * π)⁻¹ * (G * F * (2 * π) * (2 * π)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.2 two_pi_pos.le)
    _ = 2 * π * (G * F) := by field_simp

end QS
