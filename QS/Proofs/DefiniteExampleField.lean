module

public import QS.Proofs.DefiniteExampleGeometry
import QS.Proofs.CoreExampleRelabel
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The force-free equation and rotation identities for the actual field in the `DefiniteCircle`
example. R and Z below are the radial derivative divided by radius and the vertical derivative
of s. In these variables the Grad–Shafranov operator gives 8q + 8(6 − q) = 48. The pairing
satisfies A A' = −48. -/

@[expose] public section

namespace QS.DefiniteExample

open Real FillingExample RotationExample CoreExample Filter
open scoped ContDiff Topology

noncomputable section

def R (x : E3) : ℝ := 4 * (q x - 4 - 2 * x 2 ^ 2)
def Z (x : E3) : ℝ := 8 * (6 - q x) * x 2
def A (x : E3) : ℝ := pairing (s x)

theorem ds (x : E3) :
    HasFDerivAt s (lin3 (x 0 * R x) (x 1 * R x) (Z x)) x := by
  have dq := hasFDerivAt_q x
  have h := d3_add (d3_sq (d3_sub dq (hasFDerivAt_lin3_const 4 x)))
    (d3_mul (d3_sub (hasFDerivAt_lin3_const 24 x) (d3_const_mul 4 dq))
      (d3_sq (hasFDerivAt_coord2 x)))
  exact d3_congr h (by unfold R; ring) (by unfold R; ring) (by unfold Z; ring)

theorem grad (x : E3) : gradient s x = !₂[x 0 * R x, x 1 * R x, Z x] :=
  gradient_of_lin3 (ds x)

theorem dR (x : E3) : HasFDerivAt R (lin3 (8 * x 0) (8 * x 1) (-16 * x 2)) x := by
  have h := d3_const_mul 4 (d3_sub (d3_sub (hasFDerivAt_q x) (hasFDerivAt_lin3_const 4 x))
    (d3_const_mul 2 (d3_sq (hasFDerivAt_coord2 x))))
  exact d3_congr h (by ring) (by ring) (by ring)

theorem dZ (x : E3) :
    HasFDerivAt Z (lin3 (-16 * x 0 * x 2) (-16 * x 1 * x 2) (8 * (6 - q x))) x := by
  have h := d3_mul (d3_const_mul 8 (d3_sub (hasFDerivAt_lin3_const 6 x) (hasFDerivAt_q x)))
    (hasFDerivAt_coord2 x)
  exact d3_congr h (by ring) (by ring) (by ring)

theorem grad_signed (ε : ℝ) (x : E3) : gradient (ε • s) x = ε • gradient s x := by
  have h : HasDerivAt (fun t : ℝ => ε * t) ε (s x) := by
    simpa using (hasDerivAt_id' (s x)).const_mul ε
  exact gradient_comp_real h (ds x).differentiableAt

theorem grad_axis {x : E3} (hx : x ∈ Γ) : gradient s x = 0 := by
  rw [grad, vec3_eq_zero_iff]
  norm_num [R, Z, hx.1, hx.2]

theorem regular {x : E3} (hx : x ∈ U \ Γ) : gradient s x ≠ 0 := by
  rw [grad, ne_eq, vec3_eq_zero_iff]
  rintro ⟨h0, h1, hz⟩
  have hq := q_pos hx.1
  have hR : R x = 0 := by
    have h : q x * R x = 0 := by
      unfold q
      linear_combination x 0 * h0 + x 1 * h1
    exact (mul_eq_zero.mp h).resolve_left hq.ne'
  have h2 : x 2 = 0 := (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) (by linarith [hx.1.1]))
  unfold R at hR
  rw [h2] at hR
  exact hx.2 ⟨by linarith, h2⟩

theorem radicand_pos {t : ℝ} (ht : t < 1 / 4) : 0 < 64 - 96 * t := by linarith

theorem pairing_smooth : ContDiffOn ℝ ∞ pairing I :=
  ContDiffOn.sqrt (by fun_prop) fun _ ht => (radicand_pos ht.2).ne'

theorem A_pos {x : E3} (hx : x ∈ U) : 0 < A x := Real.sqrt_pos.mpr (radicand_pos hx.2)

theorem dA {x : E3} (hx : x ∈ U) :
    HasFDerivAt A (lin3 (-48 * (x 0 * R x) / A x) (-48 * (x 1 * R x) / A x)
      (-48 * Z x / A x)) x := by
  have h := (((hasDerivAt_id' (s x)).const_mul 96).const_sub 64).sqrt (radicand_pos hx.2).ne'
  exact d3_congr (d3_comp h (ds x)) (by unfold A pairing; ring)
    (by unfold A pairing; ring) (by unfold A pairing; ring)

/-! ### Algebra of the rotation -/

theorem norm_K (x : E3) : ‖cross north x‖ ^ 2 = q x := by
  rw [norm_sq_eq3, cross_north_apply]
  simp [q]
  ring

theorem orthogonal (x : E3) : inner ℝ (cross north x) (gradient s x) = 0 := by
  rw [grad, inner_eq3, cross_north_apply]
  simp
  ring

variable {x : E3} {ε : ℝ}

theorem pairing_field (ε : ℝ) (hx : x ∈ U) :
    inner ℝ (field ε x) (cross north x) = A x := by
  simp only [field, real_inner_smul_left, inner_add_left, inner_cross_self_left, zero_add,
    real_inner_self_eq_norm_sq, norm_K, A]
  field_simp [(q_pos hx).ne']

theorem field_ne_zero (ε : ℝ) (hx : x ∈ U) : field ε x ≠ 0 := by
  intro h
  have he := pairing_field ε hx
  rw [h, inner_zero_left] at he
  exact (A_pos hx).ne he

theorem tangent (ε : ℝ) (x : E3) : inner ℝ (field ε x) (gradient s x) = 0 := by
  simp only [field, grad_signed, cross_smul_right', real_inner_smul_left, inner_add_left,
    inner_cross_self_right, orthogonal, mul_zero, add_zero]

theorem cross_field (ε : ℝ) (hx : x ∈ U) :
    cross (field ε x) (cross north x) = ε • gradient s x := by
  rw [cross_swap]
  simp only [field, grad_signed, cross_smul_right', cross_add_right', cross_cross_eq,
    orthogonal, real_inner_self_eq_norm_sq, norm_K, cross_self_eq_zero, zero_smul, smul_zero,
    add_zero, zero_sub, smul_neg, neg_neg]
  rw [smul_comm ε, smul_smul, inv_mul_cancel₀ (q_pos hx).ne', one_smul]

theorem decomposition (ε : ℝ) (hx : x ∈ U) :
    strengthSq (field ε) x • cross north x =
      pairing (s x) • field ε x + ε • cross (gradient s x) (field ε x) := by
  rw [← cross_smul_left' ε, ← cross_field ε hx, cross_swap (cross _ _), cross_cross_eq,
    pairing_field ε hx, real_inner_self_eq_norm_sq]
  unfold strengthSq A
  module

theorem field_axis (ε : ℝ) (hx : x ∈ Γ) : field ε x = (2 : ℝ) • cross north x := by
  have ha : pairing (s x) = 8 := by
    rw [s_axis hx, pairing]
    norm_num
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  simp only [field, grad_signed, grad_axis hx, smul_zero, cross_zero_right,
    zero_add, ha, hx.1, smul_smul]
  norm_num

/-! ### Cartesian form away from the rotation axis -/

def components (ε : ℝ) (x : E3) : E3 :=
  !₂[(ε * Z x * x 0 - A x * x 1) / q x, (ε * Z x * x 1 + A x * x 0) / q x, -ε * R x]

theorem field_eq (ε : ℝ) (hq : q x ≠ 0) : field ε x = components ε x := by
  have hd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  simp only [field, grad_signed, grad, cross_north_apply]
  apply ext3 <;> simp only [components, A, cross_apply0, cross_apply1, cross_apply2,
    vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> field_simp <;> ring_nf
  rw [hd]
  ring

theorem field_rot (ε : ℝ) (hx : x ∈ U) (v : ℝ) :
    field ε (rotatePoint 0 north v x) = rotateVector north v (field ε x) := by
  rw [field_eq ε (q_pos (rot_mem hx v)).ne', field_eq ε (q_pos hx).ne', rotateVector_north]
  apply ext3 <;> simp only [components, R, Z, A, q_rot, s_rot, rotatePoint_apply0,
    rotatePoint_apply1, rotatePoint_apply2, vec3_apply0, vec3_apply1, vec3_apply2,
    fin3_apply0, fin3_apply1, fin3_apply2] <;> ring

theorem smooth_field (ε : ℝ) : ContDiffOn ℝ ∞ (field ε) U := by
  have hq : ∀ x ∈ U, q x ≠ 0 := fun _ hx => (q_pos hx).ne'
  have hA : ContDiffOn ℝ ∞ A U :=
    ContDiffOn.sqrt (contDiff_const.sub (contDiff_const.mul contDiff_s)).contDiffOn
      fun _ hx => (radicand_pos hx.2).ne'
  have hZ : ContDiff ℝ ∞ fun y : E3 => ε * Z y :=
    contDiff_const.mul ((contDiff_const.mul (contDiff_const.sub (contDiff_q ∞))).mul
      (contDiff_coord ∞ 2))
  refine ContDiffOn.congr (f := components ε) ?_ fun _ hx => field_eq ε (hq _ hx)
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · exact (((hZ.mul (contDiff_coord ∞ 0)).contDiffOn.sub
      (hA.mul (contDiff_coord ∞ 1).contDiffOn))).div (contDiff_q ∞).contDiffOn hq
  · exact (((hZ.mul (contDiff_coord ∞ 1)).contDiffOn.add
      (hA.mul (contDiff_coord ∞ 0).contDiffOn))).div (contDiff_q ∞).contDiffOn hq
  · exact (contDiff_const.mul (contDiff_const.mul (((contDiff_q ∞).sub contDiff_const).sub
      (contDiff_const.mul ((contDiff_coord ∞ 2).pow 2))))).contDiffOn

/-- The two differential equations share the same Cartesian derivatives. -/
theorem div_curl (hε : ε = 1 ∨ ε = -1) (hx : x ∈ U) :
    divergence (field ε) x = 0 ∧ curl (field ε) x = (48 * ε / A x) • field ε x := by
  have hq := (q_pos hx).ne'
  have ha := (A_pos hx).ne'
  have hq' : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hq
  have h : field ε =ᶠ[𝓝 x] components ε :=
    eventually_of_mem (isOpen_U.mem_nhds hx) fun _ hy => field_eq ε (q_pos hy).ne'
  have dz := d3_const_mul ε (dZ x)
  have da := dA hx
  have h0 := d3_div (d3_sub (d3_mul dz (hasFDerivAt_coord0 x))
    (d3_mul da (hasFDerivAt_coord1 x))) (hasFDerivAt_q x) hq
  have h1 := d3_div (d3_add (d3_mul dz (hasFDerivAt_coord1 x))
    (d3_mul da (hasFDerivAt_coord0 x))) (hasFDerivAt_q x) hq
  have h2 := d3_const_mul (-ε) (dR x)
  rw [Axi.divergence_congr h, Axi.curl_congr h, h.eq_of_nhds]
  unfold components
  rw [divergence_vec3 h0 h1 h2, curl_vec3 h0 h1 h2]
  constructor
  · simp only [q]
    field_simp
    ring
  · rcases hε with rfl | rfl <;> apply ext3 <;>
      simp only [fin3_apply0, fin3_apply1, fin3_apply2, PiLp.smul_apply, smul_eq_mul, q] <;> field_simp <;> ring

theorem equilibrium (hε : ε = 1 ∨ ε = -1) (p₀ : ℝ) :
    IsEquilibrium U (field ε) (fun _ => p₀) where
  isOpen := isOpen_U
  field_smooth := smooth_field ε
  pressure_smooth := contDiffOn_const
  nonzero := fun _ hx => field_ne_zero ε hx
  solenoidal := fun _ hx => (div_curl hε hx).1
  balance x hx := by
    rw [(div_curl hε hx).2, cross_smul_left', cross_self_eq_zero, smul_zero]
    exact (gradient_const x p₀).symm

end

end QS.DefiniteExample
