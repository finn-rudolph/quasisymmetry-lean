module

public import QS.Proofs.ForceFreeExampleGeometry
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The force-free field of the example. With `F = √(1 - 2 lab)` and `∇φ = (-y, x, 0)/q`,
`field = (1/4) ∇lab × ∇φ + F ∇φ`; since `Δ* lab = 16`, `curl field = mult • field` with
`mult = -4/F`. The identities are rational in the coordinates and `F`. -/

@[expose] public section

namespace QS.ForceFreeExample

open QS.FillingExample Real

noncomputable section

/-- The swirl `√(1 - 2 lab)`, the toroidal flux function. -/
def swirl (x : E3) : ℝ := √(1 - 2 * lab x)

/-- The field `(1/4) ∇lab × ∇φ + swirl ∇φ`. -/
def field (x : E3) : E3 :=
  !₂[-2 * (2 - q x) * x 2 * x 0 / q x - swirl x * x 1 / q x,
    -2 * (2 - q x) * x 2 * x 1 / q x + swirl x * x 0 / q x,
    Kz x]

/-- The force-free multiplier `-4/√(1 - 2 lab)`. -/
def mult (x : E3) : ℝ := -4 / swirl x

theorem one_sub_two_lab_pos {x : E3} (hx : x ∈ dom) : 0 < 1 - 2 * lab x := by
  have := hx.2; linarith

theorem swirl_pos {x : E3} (hx : x ∈ dom) : 0 < swirl x :=
  Real.sqrt_pos.2 (one_sub_two_lab_pos hx)

theorem hasFDerivAt_swirl {x : E3} (hx : x ∈ dom) :
    HasFDerivAt swirl (lin3 (-(4 * x 0 * Kz x) / swirl x) (-(4 * x 1 * Kz x) / swirl x)
      (-(8 * (2 - q x) * x 2) / swirl x)) x := by
  have h1 := (((hasDerivAt_id' (lab x)).const_mul 2).const_sub 1).sqrt
    (one_sub_two_lab_pos hx).ne'
  have h2 := d3_comp h1 (hasFDerivAt_lab x)
  exact d3_congr h2 (by unfold swirl; ring) (by unfold swirl; ring) (by unfold swirl; ring)

theorem cross_self (v : E3) : cross v v = 0 := by
  apply ext3 <;> simp [cross_apply0, cross_apply1, cross_apply2] <;> ring

theorem cross_smul_left (v w : E3) (k : ℝ) : cross (k • v) w = k • cross v w := by
  apply ext3 <;> simp only [cross_apply0, cross_apply1, cross_apply2, PiLp.smul_apply,
    smul_eq_mul] <;> ring

theorem curl_field {x : E3} (hx : x ∈ dom) : curl field x = mult x • field x := by
  have hq : q x ≠ 0 := (q_pos_of_mem_dom hx).ne'
  have hF : swirl x ≠ 0 := (swirl_pos hx).ne'
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have hq' : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hq
  have dq := hasFDerivAt_q x
  have dF := hasFDerivAt_swirl hx
  have h0 := d3_sub (d3_div (d3_mul (d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x)
    (d3_sub (hasFDerivAt_lin3_const 2 x) dq)) (hasFDerivAt_coord2 x)) (hasFDerivAt_coord0 x)) dq hq)
    (d3_div (d3_mul dF (hasFDerivAt_coord1 x)) dq hq)
  have h1 := d3_add (d3_div (d3_mul (d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x)
    (d3_sub (hasFDerivAt_lin3_const 2 x) dq)) (hasFDerivAt_coord2 x)) (hasFDerivAt_coord1 x)) dq hq)
    (d3_div (d3_mul dF (hasFDerivAt_coord0 x)) dq hq)
  have h2 := d3_sub (d3_sub dq (hasFDerivAt_lin3_const 1 x))
    (d3_mul (hasFDerivAt_lin3_const 2 x) (d3_sq (hasFDerivAt_coord2 x)))
  show curl (fun y : E3 => !₂[-2 * (2 - q y) * y 2 * y 0 / q y - swirl y * y 1 / q y,
    -2 * (2 - q y) * y 2 * y 1 / q y + swirl y * y 0 / q y, q y - 1 - 2 * y 2 ^ 2]) x = _
  rw [curl_vec3 h0 h1 h2]
  apply ext3 <;> simp only [fin3_apply0, fin3_apply1, fin3_apply2, PiLp.smul_apply, smul_eq_mul,
    field, mult, Kz, hqd] <;> field_simp <;> ring

theorem divergence_field {x : E3} (hx : x ∈ dom) : divergence field x = 0 := by
  have hq : q x ≠ 0 := (q_pos_of_mem_dom hx).ne'
  have hF : swirl x ≠ 0 := (swirl_pos hx).ne'
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have hq' : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hq
  have dq := hasFDerivAt_q x
  have dF := hasFDerivAt_swirl hx
  have h0 := d3_sub (d3_div (d3_mul (d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x)
    (d3_sub (hasFDerivAt_lin3_const 2 x) dq)) (hasFDerivAt_coord2 x)) (hasFDerivAt_coord0 x)) dq hq)
    (d3_div (d3_mul dF (hasFDerivAt_coord1 x)) dq hq)
  have h1 := d3_add (d3_div (d3_mul (d3_mul (d3_mul (hasFDerivAt_lin3_const (-2) x)
    (d3_sub (hasFDerivAt_lin3_const 2 x) dq)) (hasFDerivAt_coord2 x)) (hasFDerivAt_coord1 x)) dq hq)
    (d3_div (d3_mul dF (hasFDerivAt_coord0 x)) dq hq)
  have h2 := d3_sub (d3_sub dq (hasFDerivAt_lin3_const 1 x))
    (d3_mul (hasFDerivAt_lin3_const 2 x) (d3_sq (hasFDerivAt_coord2 x)))
  show divergence (fun y : E3 => !₂[-2 * (2 - q y) * y 2 * y 0 / q y - swirl y * y 1 / q y,
    -2 * (2 - q y) * y 2 * y 1 / q y + swirl y * y 0 / q y, q y - 1 - 2 * y 2 ^ 2]) x = 0
  rw [divergence_vec3 h0 h1 h2]
  simp only [Kz, hqd]
  field_simp
  ring

theorem field_tangent {x : E3} (hx : x ∈ dom) : inner ℝ (field x) (gradient lab x) = 0 := by
  have hq : q x ≠ 0 := (q_pos_of_mem_dom hx).ne'
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have hq' : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hq
  rw [gradient_lab, inner_eq3]
  simp only [field, Kz, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1,
    fin3_apply2, hqd]
  field_simp
  ring

theorem field_ne_zero {x : E3} (hx : x ∈ dom) : field x ≠ 0 := by
  have hq : q x ≠ 0 := (q_pos_of_mem_dom hx).ne'
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have hF := swirl_pos hx
  intro h
  rw [show field x = !₂[-2 * (2 - q x) * x 2 * x 0 / q x - swirl x * x 1 / q x,
    -2 * (2 - q x) * x 2 * x 1 / q x + swirl x * x 0 / q x, Kz x] from rfl, vec3_eq_zero_iff] at h
  obtain ⟨h0, h1, -⟩ := h
  have key : x 0 * (-2 * (2 - q x) * x 2 * x 1 / q x + swirl x * x 0 / q x) -
      x 1 * (-2 * (2 - q x) * x 2 * x 0 / q x - swirl x * x 1 / q x) = swirl x := by
    field_simp; rw [hqd]; ring
  rw [h0, h1] at key
  simp at key
  linarith

theorem contDiffOn_swirl : ContDiffOn ℝ ⊤ swirl dom := by
  unfold swirl
  exact ContDiffOn.sqrt (contDiff_const.sub (contDiff_const.mul (contDiff_lab ⊤))).contDiffOn
    fun x hx => (one_sub_two_lab_pos hx).ne'

theorem contDiffOn_field : ContDiffOn ℝ ⊤ field dom := by
  have hq : ∀ x ∈ dom, q x ≠ 0 := fun x hx => (q_pos_of_mem_dom hx).ne'
  have hF := contDiffOn_swirl
  have hpol : ContDiff ℝ ⊤ fun x : E3 => -2 * (2 - q x) * x 2 :=
    (contDiff_const.mul (contDiff_const.sub (contDiff_q ⊤))).mul (contDiff_coord ⊤ 2)
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · show ContDiffOn ℝ ⊤ (fun x : E3 => -2 * (2 - q x) * x 2 * x 0 / q x - swirl x * x 1 / q x) dom
    exact ((hpol.mul (contDiff_coord ⊤ 0)).contDiffOn.div (contDiff_q ⊤).contDiffOn hq).sub
      ((hF.mul (contDiff_coord ⊤ 1).contDiffOn).div (contDiff_q ⊤).contDiffOn hq)
  · show ContDiffOn ℝ ⊤ (fun x : E3 => -2 * (2 - q x) * x 2 * x 1 / q x + swirl x * x 0 / q x) dom
    exact ((hpol.mul (contDiff_coord ⊤ 1)).contDiffOn.div (contDiff_q ⊤).contDiffOn hq).add
      ((hF.mul (contDiff_coord ⊤ 0).contDiffOn).div (contDiff_q ⊤).contDiffOn hq)
  · show ContDiffOn ℝ ⊤ (fun x : E3 => q x - 1 - 2 * x 2 ^ 2) dom
    exact (((contDiff_q ⊤).sub contDiff_const).sub
      (contDiff_const.mul ((contDiff_coord ⊤ 2).pow 2))).contDiffOn

theorem field_balance {x : E3} (hx : x ∈ dom) :
    cross (curl field x) (field x) = gradient (fun _ => (0 : ℝ)) x := by
  rw [curl_field hx, cross_smul_left, cross_self, smul_zero]
  exact (gradient_const x 0).symm

theorem mult_ne_zero {x : E3} (hx : x ∈ dom) : mult x ≠ 0 := by
  unfold mult
  exact div_ne_zero (by norm_num) (swirl_pos hx).ne'

/-! ### The field at frame points -/

theorem lab_frame (ψ a b c : ℝ) :
    lab (frame ψ a b c) = (a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * (2 - (a ^ 2 + b ^ 2)) * c ^ 2 := by
  unfold lab; rw [q_frame, frame_apply2]

theorem field_frame {P : ℝ} (hP : P ≠ 0) (ψ Z : ℝ) :
    field (frame ψ P 0 Z) =
      frame ψ (-2 * (2 - P ^ 2) * Z / P) (swirl (frame ψ P 0 Z) / P) (P ^ 2 - 1 - 2 * Z ^ 2) := by
  have hq := q_frame ψ P 0 Z
  simp only [zero_pow two_ne_zero, add_zero] at hq
  apply ext3 <;>
    simp only [field, Kz, hq, vec3_apply0, vec3_apply1, vec3_apply2, frame_apply0, frame_apply1,
      frame_apply2] <;> field_simp <;> ring

theorem gradient_lab_frame (ψ P Z : ℝ) :
    gradient lab (frame ψ P 0 Z) =
      frame ψ (4 * P * (P ^ 2 - 1 - 2 * Z ^ 2)) 0 (8 * (2 - P ^ 2) * Z) := by
  rw [gradient_lab]
  have hq := q_frame ψ P 0 Z
  simp only [Kz, hq, frame_apply0, frame_apply1, frame_apply2]
  apply ext3 <;> simp [frame] <;> ring

/-- The `c` row of a field in the frame at a frame point. -/
theorem c_row_lab (ψ P Z Ba Bb Bc wa wb wc : ℝ) :
    inner ℝ (gradient lab (frame ψ P 0 Z)) (cross (frame ψ Ba Bb Bc) (frame ψ wa wb wc)) /
        ‖gradient lab (frame ψ P 0 Z)‖ ^ 2 =
      (4 * P * (P ^ 2 - 1 - 2 * Z ^ 2) * (Bb * wc - Bc * wb) +
          8 * (2 - P ^ 2) * Z * (Ba * wb - Bb * wa)) /
        ((4 * P * (P ^ 2 - 1 - 2 * Z ^ 2)) ^ 2 + (8 * (2 - P ^ 2) * Z) ^ 2) := by
  rw [gradient_lab_frame, cross_frame, inner_frame, norm_sq_frame]
  ring_nf

end

end QS.ForceFreeExample
