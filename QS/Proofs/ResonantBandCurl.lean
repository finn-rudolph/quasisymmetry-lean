module

public import QS.Defs.RotationMatch
import QS.Proofs.FillingExampleCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The azimuthal field `c ∇φ = (c / ‖R‖²) R`, `R = e × (x - o)`, is curl-free off the line
`o + ℝ e` (`statements/ResonantAzimuthal.md`). The proof is the
coordinate calculus of `FillingExampleCalculus`; `e` need not be a unit vector. -/

public section

namespace QS.ResonantBand

open QS.FillingExample

noncomputable section

/-- The coordinates of `rotationField o e`. -/
private theorem rotationField_coords (o e y : E3) :
    rotationField o e y =
      !₂[e 1 * (y 2 - o 2) - e 2 * (y 1 - o 1), e 2 * (y 0 - o 0) - e 0 * (y 2 - o 2),
        e 0 * (y 1 - o 1) - e 1 * (y 0 - o 0)] := by
  apply ext3 <;> simp [rotationField, cross_apply0, cross_apply1, cross_apply2]

/-- The azimuthal field in coordinates. -/
private theorem azimuthal_coords (o e : E3) (c : ℝ) :
    (fun y => (c / ‖rotationField o e y‖ ^ 2) • rotationField o e y) = fun y =>
      let r0 := e 1 * (y 2 - o 2) - e 2 * (y 1 - o 1)
      let r1 := e 2 * (y 0 - o 0) - e 0 * (y 2 - o 2)
      let r2 := e 0 * (y 1 - o 1) - e 1 * (y 0 - o 0)
      (!₂[c * r0 / (r0 ^ 2 + r1 ^ 2 + r2 ^ 2), c * r1 / (r0 ^ 2 + r1 ^ 2 + r2 ^ 2),
        c * r2 / (r0 ^ 2 + r1 ^ 2 + r2 ^ 2)] : E3) := by
  funext y
  rw [rotationField_coords, norm_sq_eq3]
  apply ext3 <;> simp <;> ring

/-- The curl of a field depends only on its germ. -/
theorem curl_congr {F G : E3 → E3} {x : E3} (h : F =ᶠ[nhds x] G) : curl F x = curl G x := by
  unfold curl partialDeriv
  rw [h.fderiv_eq]

/-- Off the line, `c ∇φ` has zero curl. -/
theorem curl_azimuthal (o e : E3) (c : ℝ) {x : E3} (hx : rotationField o e x ≠ 0) :
    curl (fun y => (c / ‖rotationField o e y‖ ^ 2) • rotationField o e y) x = 0 := by
  rw [azimuthal_coords]
  have hnorm : ‖rotationField o e x‖ ^ 2 = (e 1 * (x 2 - o 2) - e 2 * (x 1 - o 1)) ^ 2 +
      (e 2 * (x 0 - o 0) - e 0 * (x 2 - o 2)) ^ 2 + (e 0 * (x 1 - o 1) - e 1 * (x 0 - o 0)) ^ 2 := by
    rw [rotationField_coords, norm_sq_eq3]
    simp
  have hq : (e 1 * (x 2 - o 2) - e 2 * (x 1 - o 1)) ^ 2 + (e 2 * (x 0 - o 0) - e 0 * (x 2 - o 2)) ^ 2
      + (e 0 * (x 1 - o 1) - e 1 * (x 0 - o 0)) ^ 2 ≠ 0 := by
    rw [← hnorm]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have d0 := hasFDerivAt_coord0 x
  have d1 := hasFDerivAt_coord1 x
  have d2 := hasFDerivAt_coord2 x
  have k := fun a : ℝ => hasFDerivAt_lin3_const a x
  have h0 := d3_sub (d3_mul (k (e 1)) (d3_sub d2 (k (o 2)))) (d3_mul (k (e 2)) (d3_sub d1 (k (o 1))))
  have h1 := d3_sub (d3_mul (k (e 2)) (d3_sub d0 (k (o 0)))) (d3_mul (k (e 0)) (d3_sub d2 (k (o 2))))
  have h2 := d3_sub (d3_mul (k (e 0)) (d3_sub d1 (k (o 1)))) (d3_mul (k (e 1)) (d3_sub d0 (k (o 0))))
  have hQ := d3_add (d3_add (d3_sq h0) (d3_sq h1)) (d3_sq h2)
  rw [curl_vec3 (d3_div (d3_mul (k c) h0) hQ hq) (d3_div (d3_mul (k c) h1) hQ hq)
    (d3_div (d3_mul (k c) h2) hQ hq), vec3_eq_zero_iff]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end

end QS.ResonantBand
