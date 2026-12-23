module

public import QS.Proofs.FillingExampleChart
public import QS.Proofs.FillingExampleReparam
public import QS.Defs.Rotation
public import QS.Defs.Equilibrium
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The resonant field `e_φ / R`: derivatives, rotation symmetry, and the joint chart
on each level, with the meridian run at speed proportional to `ρ³`. -/

@[expose] public section

namespace QS.FillingExample

open Real

noncomputable section

theorem contDiff_coord (n : WithTop ℕ∞) (i : Fin 3) : ContDiff ℝ n fun x : E3 => x i :=
  (contDiff_piLp 2).1 contDiff_id i

theorem contDiff_q (n : WithTop ℕ∞) : ContDiff ℝ n q := by
  unfold q; exact ((contDiff_coord n 0).pow 2).add ((contDiff_coord n 1).pow 2)

theorem contDiff_s (n : WithTop ℕ∞) : ContDiff ℝ n s := by
  unfold s
  exact ((contDiff_q n).sub contDiff_const).pow 2 |>.add ((contDiff_q n).mul ((contDiff_coord n 2).pow 2))

theorem q_ne_zero_of_mem_U {x : E3} (hx : x ∈ U) : q x ≠ 0 := (q_pos hx).ne'

/-! ### Derivatives -/

theorem curl_resonant {x : E3} (hx : x ∈ U) : curl resonant x = 0 := by
  have hq := q_ne_zero_of_mem_U hx
  show curl (fun y : E3 => !₂[-y 1 / q y, y 0 / q y, 0]) x = 0
  rw [curl_vec3 (d3_div (d3_neg (hasFDerivAt_coord1 x)) (hasFDerivAt_q x) hq)
    (d3_div (hasFDerivAt_coord0 x) (hasFDerivAt_q x) hq) (hasFDerivAt_lin3_const 0 x),
    vec3_eq_zero_iff]
  refine ⟨by ring, by ring, ?_⟩
  have : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  field_simp
  rw [this]; ring

theorem divergence_resonant {x : E3} (hx : x ∈ U) : divergence resonant x = 0 := by
  have hq := q_ne_zero_of_mem_U hx
  show divergence (fun y : E3 => !₂[-y 1 / q y, y 0 / q y, 0]) x = 0
  rw [divergence_vec3 (d3_div (d3_neg (hasFDerivAt_coord1 x)) (hasFDerivAt_q x) hq)
    (d3_div (hasFDerivAt_coord0 x) (hasFDerivAt_q x) hq) (hasFDerivAt_lin3_const 0 x)]
  field_simp; ring

theorem contDiffOn_resonant : ContDiffOn ℝ ⊤ resonant U := by
  have hq : ∀ x ∈ U, q x ≠ 0 := fun x hx => q_ne_zero_of_mem_U hx
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · show ContDiffOn ℝ ⊤ (fun x : E3 => -x 1 / q x) U
    exact (contDiff_coord ⊤ 1).neg.contDiffOn.div (contDiff_q ⊤).contDiffOn hq
  · show ContDiffOn ℝ ⊤ (fun x : E3 => x 0 / q x) U
    exact (contDiff_coord ⊤ 0).contDiffOn.div (contDiff_q ⊤).contDiffOn hq
  · show ContDiffOn ℝ ⊤ (fun _ : E3 => (0 : ℝ)) U
    exact contDiffOn_const

theorem resonant_ne_zero {x : E3} (hx : x ∈ U) : resonant x ≠ 0 := by
  have hq := q_pos hx
  intro h
  rw [show resonant x = !₂[-x 1 / q x, x 0 / q x, 0] from rfl, vec3_eq_zero_iff] at h
  obtain ⟨h0, h1, -⟩ := h
  have e0 : x 1 = 0 := by field_simp at h0; linarith
  have e1 : x 0 = 0 := by field_simp at h1; linarith
  have : q x = 0 := by unfold q; rw [e0, e1]; ring
  linarith

theorem resonant_tangent (x : E3) : inner ℝ (resonant x) (gradient s x) = 0 := by
  rw [gradient_s, inner_eq3]
  simp only [resonant, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1,
    fin3_apply2]
  ring

theorem resonant_frame {P : ℝ} (hP : P ≠ 0) (ψ Z : ℝ) :
    resonant (frame ψ P 0 Z) = frame ψ 0 P⁻¹ 0 := by
  have hq := q_frame ψ P 0 Z
  simp only [zero_pow two_ne_zero, add_zero] at hq
  apply ext3 <;>
    simp only [resonant, hq, vec3_apply0, vec3_apply1, vec3_apply2, frame_apply0, frame_apply1,
      frame_apply2] <;> field_simp <;> ring

/-! ### Rotations about the vertical axis -/

theorem rotateVector_north (v : ℝ) (y : E3) :
    rotateVector north v y = !₂[cos v * y 0 - sin v * y 1, sin v * y 0 + cos v * y 1, y 2] := by
  apply ext3 <;>
    simp [rotateVector, north, cross_apply0, cross_apply1, cross_apply2, inner_eq3] <;> ring

theorem rotatePoint_north (v : ℝ) (x : E3) :
    rotatePoint 0 north v x = !₂[cos v * x 0 - sin v * x 1, sin v * x 0 + cos v * x 1, x 2] := by
  simp only [rotatePoint, sub_zero, zero_add, rotateVector_north]

theorem q_rot (v : ℝ) (x : E3) : q (rotatePoint 0 north v x) = q x := by
  rw [rotatePoint_north, q_vec3]; unfold q
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * sin_sq_add_cos_sq v

theorem s_rot (v : ℝ) (x : E3) : s (rotatePoint 0 north v x) = s x := by
  unfold s; rw [q_rot]; simp [rotatePoint_north]

theorem rot_rot_neg (v : ℝ) (x : E3) : rotatePoint 0 north v (rotatePoint 0 north (-v) x) = x := by
  rw [rotatePoint_north, rotatePoint_north]
  apply ext3 <;> simp only [fin3_apply0, fin3_apply1,
    fin3_apply2, cos_neg, sin_neg]
  · linear_combination x 0 * sin_sq_add_cos_sq v
  · linear_combination x 1 * sin_sq_add_cos_sq v

theorem image_rot_of_invariant {S : Set E3}
    (hS : ∀ v : ℝ, ∀ x ∈ S, rotatePoint 0 north v x ∈ S) (v : ℝ) :
    rotatePoint 0 north v '' S = S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact hS v x hx
  · intro x hx
    exact ⟨_, hS (-v) x hx, rot_rot_neg v x⟩

theorem mem_Γ_rot {v : ℝ} {x : E3} (hx : x ∈ Γ) : rotatePoint 0 north v x ∈ Γ := by
  rw [← s_eq_zero_iff, s_rot, s_eq_zero_iff]; exact hx

theorem mem_Γ_rot_iff (v : ℝ) (x : E3) : rotatePoint 0 north v x ∈ Γ ↔ x ∈ Γ := by
  rw [← s_eq_zero_iff, s_rot, s_eq_zero_iff]

theorem resonant_rot (v : ℝ) (x : E3) :
    resonant (rotatePoint 0 north v x) = rotateVector north v (resonant x) := by
  rw [rotateVector_north]
  show !₂[-(rotatePoint 0 north v x) 1 / q _, (rotatePoint 0 north v x) 0 / q _, 0] = _
  rw [q_rot, rotatePoint_north]
  apply ext3 <;> simp [resonant] <;> ring

theorem isRotationSymmetry_resonant : IsRotationSymmetry U Γ resonant s I 0 north := by
  intro v
  refine ⟨image_rot_of_invariant (fun v x (hx : s x < 1 / 4) => show s _ < 1 / 4 by
      rw [s_rot]; exact hx) v, fun x _ => resonant_rot v x, fun t _ => ?_⟩
  apply image_rot_of_invariant
  rintro w x ⟨⟨hU, hΓ⟩, hs⟩
  refine ⟨⟨show s _ < 1 / 4 by rw [s_rot]; exact hU, fun h => hΓ ((mem_Γ_rot_iff w x).1 h)⟩, ?_⟩
  show s _ = t
  rw [s_rot]; exact hs

theorem isAxisCircle_Γ : IsAxisCircle Γ 0 north 1 := by
  refine ⟨?_, one_pos, ?_⟩
  · rw [norm_eq3]; simp [north]
  · ext x
    simp only [Set.mem_ofPred_eq, sub_zero]
    rw [inner_eq3, show ‖x‖ = 1 ↔ ‖x‖ ^ 2 = 1 by
      constructor
      · intro h; rw [h]; norm_num
      · intro h; nlinarith [norm_nonneg x], norm_sq_eq3]
    simp only [north, vec3_apply0, vec3_apply1, vec3_apply2, mul_zero, zero_add, mul_one]
    constructor
    · rintro ⟨hq, hz⟩
      refine ⟨hz, ?_⟩
      rw [hz]; unfold q at hq; linarith
    · rintro ⟨hz, hn⟩
      refine ⟨?_, hz⟩
      unfold q; rw [hz] at hn; linarith

/-! ### The joint chart on each level -/

/-- The weight `ρ⁻³` that makes the angular row constant. -/
def resWeight (r α : ℝ) : ℝ := (rho r α ^ 3)⁻¹

variable {r : ℝ}

theorem continuous_resWeight (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (resWeight r) := by
  unfold resWeight
  exact ((continuous_rho hr0 hr1).pow 3).inv₀ fun α => (pow_pos (rho_pos hr0 hr1 α) 3).ne'

theorem resWeight_periodic : Function.Periodic (resWeight r) (2 * π) := fun α => by
  simp only [resWeight, rho_periodic α]

theorem resWeight_pos (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) : 0 < resWeight r α := by
  unfold resWeight; have := rho_pos hr0 hr1 α; positivity

/-- The resonant chart on the level `s = r²`. -/
def resChart (r : ℝ) : ℝ × ℝ → E3 := chart r (reparam (resWeight r)) fun _ => 0

theorem isReparam_res (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsReparam (reparam (resWeight r)) (fun _ => 0) (reparamDeriv (resWeight r)) (fun _ => 0) := by
  have hw := continuous_resWeight hr0 hr1
  have hp := resWeight_periodic (r := r)
  have hpos := resWeight_pos hr0 hr1
  exact {
    contDiffA := contDiff_reparam hw hp hpos
    contDiffg := contDiff_const
    derivA := hasDerivAt_reparam hw hp hpos
    derivg := fun θ => hasDerivAt_const θ 0
    addA := reparam_add_int_mul hw hp hpos
    injA := (reparam_strictMono hw hp hpos).injective
    surjA := fun α => ⟨thetaOf (resWeight r) α, reparam_thetaOf hw hp hpos α⟩
    perg := fun _ => rfl }

/-- The `c` row of a field in the frame at a meridian point. -/
theorem c_row_frame (ψ P Z Ba Bb Bc wa wb wc : ℝ) :
    inner ℝ (gradient s (frame ψ P 0 Z)) (cross (frame ψ Ba Bb Bc) (frame ψ wa wb wc)) /
        ‖gradient s (frame ψ P 0 Z)‖ ^ 2 =
      (P * (4 * (P ^ 2 - 1) + 2 * Z ^ 2) * (Bb * wc - Bc * wb) +
          2 * P ^ 2 * Z * (Ba * wb - Bb * wa)) /
        ((P * (4 * (P ^ 2 - 1) + 2 * Z ^ 2)) ^ 2 + (2 * P ^ 2 * Z) ^ 2) := by
  rw [gradient_s_frame, cross_frame, inner_frame, norm_sq_frame]
  ring_nf

theorem gradient_norm_ne_zero (hr0 : 0 < r) (hr1 : r < 1 / 2) (α : ℝ) :
    (rho r α * (4 * (rho r α ^ 2 - 1) + 2 * zeta r α ^ 2)) ^ 2 +
      (2 * rho r α ^ 2 * zeta r α) ^ 2 ≠ 0 := by
  have hmem := chart_mem_leaf (A := fun _ => α) (g := fun _ => 0) hr0 hr1 (0, 0)
  rw [leaf_eq (sq_mem_I hr0 hr1)] at hmem
  have hx : chart r (fun _ => α) (fun _ => 0) (0, 0) ∈ U \ Γ := by
    have := (leaf_eq (sq_mem_I hr0 hr1)).symm ▸ hmem
    exact this.1
  have h := grad_s_ne_zero hx
  simp only [chart] at h
  rw [gradient_s_frame] at h
  intro h0
  apply h
  apply frame_ne_zero_iff_aux h0
where
  frame_ne_zero_iff_aux {a c : ℝ} {ψ : ℝ} (h0 : a ^ 2 + c ^ 2 = 0) : frame ψ a 0 c = 0 := by
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    subst ha hc; apply ext3 <;> simp [frame]

end

end QS.FillingExample
