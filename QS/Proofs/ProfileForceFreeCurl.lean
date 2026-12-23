module

public import QS.Defs.Rotation
public import QS.Proofs.ProfileForceFreeRotation
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Curl calculus for the force-free conclusion of `QS.Rigidity`.
The multiplier `⟨curl B, B⟩ / |B|²`: it represents every force-free multiplier, it is smooth,
it is conserved along `B` (`div curl = 0`), it is invariant under a rotation symmetry of `B`
(rotations preserve the curl), and it vanishes where `B` is parallel to the rotation field. -/

public section

namespace QS
namespace ProfileForceFree

open Filter Topology Set
open scoped ContDiff

/-- The multiplier read off from the field. -/
noncomputable def mult (B : E3 → E3) (x : E3) : ℝ := inner ℝ (curl B x) (B x) / ‖B x‖ ^ 2

theorem mult_def (B : E3 → E3) (x : E3) :
    mult B x = inner ℝ (curl B x) (B x) / ‖B x‖ ^ 2 := by
  rw [mult]

/-- A vector with zero cross product with a nonzero `w` is a multiple of `w`. -/
theorem eq_smul_of_cross_eq_zero {u w : E3} (h : cross u w = 0) (hw : w ≠ 0) :
    u = (inner ℝ u w / ‖w‖ ^ 2) • w := by
  have h1 := cross_cross_eq_left u w w
  rw [h, cross_zero_left, real_inner_self_eq_norm_sq] at h1
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have h2 : ‖w‖ ^ 2 • u = inner ℝ u w • w := (sub_eq_zero.1 h1.symm).symm
  calc u = (‖w‖ ^ 2)⁻¹ • (‖w‖ ^ 2 • u) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = _ := by rw [h2, smul_smul, div_eq_inv_mul]

/-- Two vectors orthogonal to both `B` and `K` with `B × K ≠ 0` are parallel. -/
theorem cross_eq_zero_of_perp {u w B K : E3} (huB : inner ℝ u B = 0) (huK : inner ℝ u K = 0)
    (hwB : inner ℝ w B = 0) (hwK : inner ℝ w K = 0) (hBK : cross B K ≠ 0) : cross u w = 0 := by
  have hu := smul_of_inner_eq_zero huB huK
  have hw := smul_of_inner_eq_zero hwB hwK
  set N := cross B K
  have hn : ‖N‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hBK)
  have h : (‖N‖ ^ 2 * ‖N‖ ^ 2) • cross u w = 0 := by
    rw [← smul_smul, ← cross_smul_right, ← cross_smul_left, hu, hw, cross_smul_left,
      cross_smul_right, cross_self_eq_zero, smul_zero, smul_zero]
  exact (smul_eq_zero.1 h).resolve_left (mul_ne_zero hn hn)

theorem mult_eq {B : E3 → E3} {μ : E3 → ℝ} {x : E3} (h : curl B x = μ x • B x) (hB : B x ≠ 0) :
    mult B x = μ x := by
  have hn : ‖B x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hB)
  rw [mult, h, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_assoc, div_self hn,
    mul_one]

theorem contDiffOn_mult {U : Set E3} {B : E3 → E3} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hne : ∀ x ∈ U, B x ≠ 0) : ContDiffOn ℝ ∞ (mult B) U := by
  refine ((contDiffOn_curl hB hU).inner ℝ hB).div (hB.norm_sq ℝ) fun x hx => ?_
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hne x hx))

/-- `div curl B = 0` makes the multiplier a first integral of `B`. -/
theorem fderiv_mult_field {U : Set E3} {B : E3 → E3} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hne : ∀ x ∈ U, B x ≠ 0) (hdiv : ∀ x ∈ U, divergence B x = 0)
    (hcurl : ∀ x ∈ U, curl B x = mult B x • B x) {x : E3} (hx : x ∈ U) :
    fderiv ℝ (mult B) x (B x) = 0 := by
  have hBx : ContDiffAt ℝ ∞ B x := hB.contDiffAt (hU.mem_nhds hx)
  have hmx : ContDiffAt ℝ ∞ (mult B) x := (contDiffOn_mult hU hB hne).contDiffAt (hU.mem_nhds hx)
  have h0 := divergence_curl_eq_zero (hBx.of_le (by norm_cast))
  have heq : curl B =ᶠ[𝓝 x] fun y => mult B y • B y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) hcurl
  rw [divergence_congr heq, divergence_smul (hmx.differentiableAt (by simp))
    (hBx.differentiableAt (by simp)), hdiv x hx, mul_zero, add_zero] at h0
  exact h0

/-- The derivative of a rotation-equivariant field is equivariant. -/
theorem fderiv_field_rotate {U : Set E3} {B : E3 → E3} {o e : E3} {v : ℝ} (hU : IsOpen U)
    (hmaps : ∀ y ∈ U, rotatePoint o e v y ∈ U) (hBd : ∀ y ∈ U, DifferentiableAt ℝ B y)
    (hrot : ∀ y ∈ U, B (rotatePoint o e v y) = rotateVector e v (B y)) {x : E3} (hx : x ∈ U)
    (h : E3) :
    fderiv ℝ B (rotatePoint o e v x) (rotateVector e v h) = rotateVector e v (fderiv ℝ B x h) := by
  have h1 : HasFDerivAt (B ∘ rotatePoint o e v)
      ((fderiv ℝ B (rotatePoint o e v x)).comp (rotL e v)) x :=
    (hBd _ (hmaps x hx)).hasFDerivAt.comp x (hasFDerivAt_rotatePoint o e v x)
  have h2 : HasFDerivAt (fun y => rotL e v (B y)) ((rotL e v).comp (fderiv ℝ B x)) x :=
    (rotL e v).hasFDerivAt.comp x (hBd x hx).hasFDerivAt
  have heq : (B ∘ rotatePoint o e v) =ᶠ[𝓝 x] fun y => rotL e v (B y) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => by simp [hrot y hy]
  have h3 := h1.unique (h2.congr_of_eventuallyEq heq)
  have h4 := congrArg (fun L : E3 →L[ℝ] E3 => L h) h3
  simpa using h4

/-- A rotation symmetry of `B` rotates its curl. -/
theorem inner_curl_rotate {U : Set E3} {B : E3 → E3} {o e : E3} (he : ‖e‖ = 1) {v : ℝ}
    (hU : IsOpen U) (hmaps : ∀ y ∈ U, rotatePoint o e v y ∈ U)
    (hBd : ∀ y ∈ U, DifferentiableAt ℝ B y)
    (hrot : ∀ y ∈ U, B (rotatePoint o e v y) = rotateVector e v (B y)) {x : E3} (hx : x ∈ U)
    (c : E3) :
    inner ℝ (curl B (rotatePoint o e v x)) (rotateVector e v c) = inner ℝ (curl B x) c := by
  have hab : ∀ a b : E3, inner ℝ (curl B (rotatePoint o e v x)) (rotateVector e v (cross a b)) =
      inner ℝ (curl B x) (cross a b) := by
    intro a b
    have h1 := inner_fderiv_sub_inner_fderiv B (rotatePoint o e v x) (rotateVector e v a)
      (rotateVector e v b)
    have h2 := inner_fderiv_sub_inner_fderiv B x a b
    rw [fderiv_field_rotate hU hmaps hBd hrot hx, fderiv_field_rotate hU hmaps hBd hrot hx,
      inner_rotateVector he, inner_rotateVector he, h2, inner_cross_eq, inner_cross_eq] at h1
    rw [rotateVector_cross he, ← h1]
  have hc : c = cross (c 0 • EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) +
      cross (c 1 • EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1) +
      cross (c 2 • EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    apply E3.ext3 <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two]
  rw [hc, rotateVector_add, rotateVector_add, inner_add_right, inner_add_right, inner_add_right,
    inner_add_right, hab, hab, hab]

/-- A rotation symmetry of `B` leaves the multiplier invariant. -/
theorem mult_rotate {U : Set E3} {B : E3 → E3} {o e : E3} (he : ‖e‖ = 1) {v : ℝ}
    (hU : IsOpen U) (hmaps : ∀ y ∈ U, rotatePoint o e v y ∈ U)
    (hBd : ∀ y ∈ U, DifferentiableAt ℝ B y)
    (hrot : ∀ y ∈ U, B (rotatePoint o e v y) = rotateVector e v (B y)) {x : E3} (hx : x ∈ U) :
    mult B (rotatePoint o e v x) = mult B x := by
  rw [mult, mult, hrot x hx, inner_curl_rotate he hU hmaps hBd hrot hx, norm_sq_rotateVector he]

/-- Where `B` is parallel to the nonvanishing rotation field on an open set, `curl B ⊥ B`. -/
theorem inner_curl_self_eq_zero {W : Set E3} {B : E3 → E3} {o e : E3} (hW : IsOpen W)
    (hBd : ∀ y ∈ W, DifferentiableAt ℝ B y)
    (haz : ∀ y ∈ W, cross (B y) (cross e (y - o)) = 0 ∧ cross e (y - o) ≠ 0) {x : E3}
    (hx : x ∈ W) : inner ℝ (curl B x) (B x) = 0 := by
  have hpar : ∀ y ∈ W, B y = (inner ℝ (B y) (cross e (y - o)) / ‖cross e (y - o)‖ ^ 2) •
      cross e (y - o) := fun y hy => eq_smul_of_cross_eq_zero (haz y hy).1 (haz y hy).2
  have he0 : ∀ y ∈ W, inner ℝ (B y) e = 0 := by
    intro y hy
    rw [hpar y hy, real_inner_smul_left, inner_cross_self_left, mul_zero]
  have hy0 : ∀ y ∈ W, inner ℝ (B y) (y - o) = 0 := by
    intro y hy
    rw [hpar y hy, real_inner_smul_left, inner_cross_self_right, mul_zero]
  have hBx := (hBd x hx).hasFDerivAt
  -- derivative of `⟨B, e⟩`
  have hd1 : ∀ h : E3, inner ℝ (fderiv ℝ B x h) e = 0 := by
    have hA : HasFDerivAt (fun y => inner ℝ (B y) e)
        ((fderivInnerCLM ℝ (B x, e)).comp ((fderiv ℝ B x).prod 0)) x :=
      hBx.inner ℝ (hasFDerivAt_const e x)
    have hZ : HasFDerivAt (fun y => inner ℝ (B y) e) (0 : E3 →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW.mem_nhds hx) he0)
    intro h
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L h) (hA.unique hZ)
    simpa [fderivInnerCLM_apply] using this
  -- derivative of `⟨B, y - o⟩`
  have hd2 : ∀ h : E3, inner ℝ (fderiv ℝ B x h) (x - o) + inner ℝ (B x) h = 0 := by
    have hA : HasFDerivAt (fun y => inner ℝ (B y) (y - o))
        ((fderivInnerCLM ℝ (B x, x - o)).comp ((fderiv ℝ B x).prod (ContinuousLinearMap.id ℝ E3)))
        x :=
      hBx.inner ℝ ((hasFDerivAt_id x).sub_const o)
    have hZ : HasFDerivAt (fun y => inner ℝ (B y) (y - o)) (0 : E3 →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW.mem_nhds hx) hy0)
    intro h
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L h) (hA.unique hZ)
    simpa [fderivInnerCLM_apply, add_comm] using this
  have hK : inner ℝ (curl B x) (cross e (x - o)) = 0 := by
    have h := inner_fderiv_sub_inner_fderiv B x e (x - o)
    rw [inner_cross_eq] at h
    rw [← h, hd1 (x - o)]
    have := hd2 e
    rw [he0 x hx] at this
    linarith
  rw [hpar x hx, real_inner_smul_right, hK, mul_zero]

end ProfileForceFree
end QS
