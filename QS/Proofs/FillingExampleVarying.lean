module

public import QS.Proofs.FillingExampleResonant
public import QS.Proofs.FillingExampleBoozer
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The varying-pressure field: derivatives, the curl `(10 y, -10 x, 0)`,
force balance with `p = p₀ - 10 s`, and the field at frame points. -/

@[expose] public section

namespace QS.FillingExample

open Real

noncomputable section

theorem curl_varying {x : E3} (hx : x ∈ U) : curl varying x = !₂[10 * x 1, -10 * x 0, 0] := by
  have hq := q_ne_zero_of_mem_U hx
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have h0 := d3_sub (d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x) (hasFDerivAt_coord0 x))
    (hasFDerivAt_coord2 x)) (d3_div (hasFDerivAt_coord1 x) (hasFDerivAt_q x) hq)
  have h1 := d3_add (d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x) (hasFDerivAt_coord1 x))
    (hasFDerivAt_coord2 x)) (d3_div (hasFDerivAt_coord0 x) (hasFDerivAt_q x) hq)
  have h2 := d3_add (d3_mul (hasFDerivAt_lin3_const 4 x) (d3_sub (hasFDerivAt_q x)
    (hasFDerivAt_lin3_const 1 x))) (d3_mul (hasFDerivAt_lin3_const 2 x)
      (d3_sq (hasFDerivAt_coord2 x)))
  show curl (fun y : E3 => !₂[-2 * y 0 * y 2 - y 1 / q y, -2 * y 1 * y 2 + y 0 / q y,
    4 * (q y - 1) + 2 * y 2 ^ 2]) x = _
  rw [curl_vec3 h0 h1 h2]
  apply ext3 <;> simp only [fin3_apply0, fin3_apply1,
    fin3_apply2] <;> field_simp <;> rw [hqd] <;> ring

theorem divergence_varying {x : E3} (hx : x ∈ U) : divergence varying x = 0 := by
  have hq := q_ne_zero_of_mem_U hx
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have h0 := d3_sub (d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x) (hasFDerivAt_coord0 x))
    (hasFDerivAt_coord2 x)) (d3_div (hasFDerivAt_coord1 x) (hasFDerivAt_q x) hq)
  have h1 := d3_add (d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x) (hasFDerivAt_coord1 x))
    (hasFDerivAt_coord2 x)) (d3_div (hasFDerivAt_coord0 x) (hasFDerivAt_q x) hq)
  have h2 := d3_add (d3_mul (hasFDerivAt_lin3_const 4 x) (d3_sub (hasFDerivAt_q x)
    (hasFDerivAt_lin3_const 1 x))) (d3_mul (hasFDerivAt_lin3_const 2 x)
      (d3_sq (hasFDerivAt_coord2 x)))
  show divergence (fun y : E3 => !₂[-2 * y 0 * y 2 - y 1 / q y, -2 * y 1 * y 2 + y 0 / q y,
    4 * (q y - 1) + 2 * y 2 ^ 2]) x = 0
  rw [divergence_vec3 h0 h1 h2]
  field_simp; ring

theorem gradient_pressure (p₀ : ℝ) (x : E3) :
    gradient (pressure p₀) x = !₂[-10 * (x 0 * K x), -10 * (x 1 * K x), -10 * (2 * q x * x 2)] := by
  have h := d3_sub (hasFDerivAt_lin3_const p₀ x) (d3_mul (hasFDerivAt_lin3_const 10 x)
    (hasFDerivAt_s x))
  rw [show pressure p₀ = fun y => p₀ - 10 * s y from rfl, gradient_of_lin3 h]
  apply ext3 <;> simp only [fin3_apply0, fin3_apply1,
    fin3_apply2] <;> ring

theorem gradient_pressure_ne_zero (p₀ : ℝ) {x : E3} (hx : x ∈ U \ Γ) :
    gradient (pressure p₀) x ≠ 0 := by
  have h := grad_s_ne_zero hx
  rw [gradient_s] at h
  rw [gradient_pressure]
  intro h0
  apply h
  rw [vec3_eq_zero_iff] at h0 ⊢
  obtain ⟨a, b, c⟩ := h0
  exact ⟨by linarith, by linarith, by linarith⟩

theorem varying_balance (p₀ : ℝ) {x : E3} (hx : x ∈ U) :
    cross (curl varying x) (varying x) = gradient (pressure p₀) x := by
  have hq := q_ne_zero_of_mem_U hx
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [curl_varying hx, gradient_pressure]
  apply ext3 <;>
    simp only [cross_apply0, cross_apply1, cross_apply2,
      fin3_apply0, fin3_apply1, fin3_apply2, varying, K] <;> field_simp <;> rw [hqd] <;> ring

theorem contDiffOn_varying : ContDiffOn ℝ ⊤ varying U := by
  have hq : ∀ x ∈ U, q x ≠ 0 := fun x hx => q_ne_zero_of_mem_U hx
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · show ContDiffOn ℝ ⊤ (fun x : E3 => -2 * x 0 * x 2 - x 1 / q x) U
    exact (((contDiff_const.mul (contDiff_coord ⊤ 0)).mul (contDiff_coord ⊤ 2)).contDiffOn).sub
      ((contDiff_coord ⊤ 1).contDiffOn.div (contDiff_q ⊤).contDiffOn hq)
  · show ContDiffOn ℝ ⊤ (fun x : E3 => -2 * x 1 * x 2 + x 0 / q x) U
    exact (((contDiff_const.mul (contDiff_coord ⊤ 1)).mul (contDiff_coord ⊤ 2)).contDiffOn).add
      ((contDiff_coord ⊤ 0).contDiffOn.div (contDiff_q ⊤).contDiffOn hq)
  · show ContDiffOn ℝ ⊤ (fun x : E3 => 4 * (q x - 1) + 2 * x 2 ^ 2) U
    exact ((contDiff_const.mul ((contDiff_q ⊤).sub contDiff_const)).add
      (contDiff_const.mul ((contDiff_coord ⊤ 2).pow 2))).contDiffOn

theorem contDiff_pressure (p₀ : ℝ) : ContDiff ℝ ⊤ (pressure p₀) := by
  show ContDiff ℝ ⊤ fun y => p₀ - 10 * s y
  exact contDiff_const.sub (contDiff_const.mul (contDiff_s ⊤))

theorem varying_ne_zero {x : E3} (hx : x ∈ U) : varying x ≠ 0 := by
  have hq := q_ne_zero_of_mem_U hx
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  intro h
  rw [show varying x = !₂[-2 * x 0 * x 2 - x 1 / q x, -2 * x 1 * x 2 + x 0 / q x,
    4 * (q x - 1) + 2 * x 2 ^ 2] from rfl, vec3_eq_zero_iff] at h
  obtain ⟨h0, h1, -⟩ := h
  have key : x 0 * (-2 * x 1 * x 2 + x 0 / q x) - x 1 * (-2 * x 0 * x 2 - x 1 / q x) = 1 := by
    field_simp; rw [hqd]; ring
  rw [h0, h1] at key
  simp at key

theorem varying_tangent (x : E3) : inner ℝ (varying x) (gradient s x) = 0 := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [gradient_s, inner_eq3]
  simp only [varying, K, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1,
    fin3_apply2]
  by_cases hq : q x = 0
  · have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rw [hq, h0, h1]; ring
  · field_simp; rw [hqd]; ring

theorem varying_frame {P : ℝ} (hP : P ≠ 0) (ψ Z : ℝ) :
    varying (frame ψ P 0 Z) = frame ψ (-2 * P * Z) P⁻¹ (4 * (P ^ 2 - 1) + 2 * Z ^ 2) := by
  have hq := q_frame ψ P 0 Z
  simp only [zero_pow two_ne_zero, add_zero] at hq
  apply ext3 <;>
    simp only [varying, hq, vec3_apply0, vec3_apply1, vec3_apply2, frame_apply0, frame_apply1,
      frame_apply2] <;> field_simp <;> ring

end

end QS.FillingExample
