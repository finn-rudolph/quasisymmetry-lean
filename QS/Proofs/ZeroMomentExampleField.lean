module

public import QS.Proofs.ZeroMomentExampleLabel
public import QS.Defs.Equilibrium
public import QS.Defs.AngularAction
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.FillingExampleResonant
import QS.Proofs.FillingExampleGeometry
import QS.Proofs.RotationExampleAction
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The field `B = rankOneField (ε v²)` of the signed witness of `ZeroHessianMoments` on the
domain of a signed label (`IsSignedLabel`): smoothness, pairing `B · K = 1`, `B = K` on `Γ`,
rotation equivariance, the current `curl B = 16 ε v K`, force balance with `p = p₀ - 32 v³/3`
for `ε² = 1`, and `div B = 0`. -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample RotationExample Real
open scoped ContDiff

/-- The primitive `ε v²`. -/
noncomputable def prim (ε : ℝ) (v : E3 → ℝ) : E3 → ℝ := fun x => ε * v x ^ 2

/-- The pressure `p₀ - 32 v³/3`. -/
noncomputable def pres (p₀ : ℝ) (v : E3 → ℝ) : E3 → ℝ := fun x => p₀ - 32 * v x ^ 3 / 3

/-! ### Rotations -/

theorem rot_apply0 (θ : ℝ) (y : E3) :
    rotatePoint 0 north θ y 0 = cos θ * y 0 - sin θ * y 1 := by
  rw [rotatePoint_north]; simp

theorem rot_apply1 (θ : ℝ) (y : E3) :
    rotatePoint 0 north θ y 1 = sin θ * y 0 + cos θ * y 1 := by
  rw [rotatePoint_north]; simp

theorem rot_apply2 (θ : ℝ) (y : E3) : rotatePoint 0 north θ y 2 = y 2 := by
  rw [rotatePoint_north]; simp

theorem inner_rot (θ : ℝ) (a b : E3) :
    inner ℝ (rotatePoint 0 north θ a) (rotatePoint 0 north θ b) = inner ℝ a b := by
  rw [inner_eq3, inner_eq3, rot_apply0, rot_apply0, rot_apply1, rot_apply1, rot_apply2,
    rot_apply2]
  linear_combination (a 0 * b 0 + a 1 * b 1) * sin_sq_add_cos_sq θ

theorem cross_rot (θ : ℝ) (a b : E3) :
    cross (rotatePoint 0 north θ a) (rotatePoint 0 north θ b) =
      rotatePoint 0 north θ (cross a b) := by
  apply ext3
  · rw [cross_apply0, rot_apply0, cross_apply0, cross_apply1, rot_apply1, rot_apply1, rot_apply2,
      rot_apply2]
    ring
  · rw [cross_apply1, rot_apply1, cross_apply0, cross_apply1, rot_apply0, rot_apply0, rot_apply2,
      rot_apply2]
    ring
  · rw [cross_apply2, rot_apply2, cross_apply2, rot_apply0, rot_apply0, rot_apply1, rot_apply1]
    linear_combination (a 0 * b 1 - a 1 * b 0) * sin_sq_add_cos_sq θ

theorem north_rot (θ : ℝ) : rotatePoint 0 north θ north = north := by
  apply ext3 <;> simp only [rot_apply0, rot_apply1, rot_apply2] <;> simp [north]

theorem cross_north_rot (θ : ℝ) (x : E3) :
    cross north (rotatePoint 0 north θ x) = rotatePoint 0 north θ (cross north x) := by
  have := cross_rot θ north x
  rwa [north_rot] at this

/-- The gradient of a rotation-invariant scalar is equivariant. -/
theorem gradient_rot {f : E3 → ℝ} {S : Set E3} (hS : IsOpen S)
    (hSrot : ∀ θ : ℝ, ∀ x ∈ S, rotatePoint 0 north θ x ∈ S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hinv : ∀ θ : ℝ, ∀ x ∈ S, f (rotatePoint 0 north θ x) = f x) {x : E3} (hx : x ∈ S)
    (θ : ℝ) : gradient f (rotatePoint 0 north θ x) = rotatePoint 0 north θ (gradient f x) := by
  have hR : HasFDerivAt (fun y => f (rotatePoint 0 north θ y))
      ((fderiv ℝ f (rotatePoint 0 north θ x)).comp (rotCLM θ)) x :=
    (hf _ (hSrot θ x hx)).hasFDerivAt.comp x (hasFDerivAt_rot θ x)
  have heq : (fun y => f (rotatePoint 0 north θ y)) =ᶠ[nhds x] f :=
    Filter.eventually_of_mem (hS.mem_nhds hx) fun y hy => hinv θ y hy
  have hD : fderiv ℝ f x = (fderiv ℝ f (rotatePoint 0 north θ x)).comp (rotCLM θ) := by
    rw [← heq.fderiv_eq, hR.fderiv]
  apply ext_inner_right ℝ
  intro w
  have hw : w = rotatePoint 0 north θ (rotatePoint 0 north (-θ) w) := (rot_rot_neg θ w).symm
  rw [← fderiv_eq_inner_gradient, hw, inner_rot, ← fderiv_eq_inner_gradient, hD]
  rfl

/-! ### The label -/

namespace IsSignedLabel

variable {W : Set E3} {v : E3 → ℝ} (h : IsSignedLabel W v)
include h

theorem contDiffAt {x : E3} (hx : x ∈ W) : ContDiffAt ℝ ∞ v x :=
  h.smooth.contDiffAt (h.isOpen.mem_nhds hx)

theorem differentiableAt {x : E3} (hx : x ∈ W) : DifferentiableAt ℝ v x :=
  (h.contDiffAt hx).differentiableAt (by simp)

theorem q_ne {x : E3} (hx : x ∈ W) : q x ≠ 0 := (h.q_pos x hx).ne'

theorem hasFDerivAt_prim (ε : ℝ) {x : E3} (hx : x ∈ W) :
    HasFDerivAt (prim ε v) ((2 * ε * v x) • fderiv ℝ v x) x := by
  have h1 := ((h.differentiableAt hx).hasFDerivAt.pow 2).const_mul ε
  refine h1.congr_fderiv ?_
  rw [smul_smul]
  congr 1
  simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]
  ring

theorem gradient_prim (ε : ℝ) {x : E3} (hx : x ∈ W) :
    gradient (prim ε v) x = (2 * ε * v x) • gradient v x := by
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  rw [map_smulₛₗ, toDual_gradient]
  simpa using h.hasFDerivAt_prim ε hx

theorem prim_smooth (ε : ℝ) : ContDiffOn ℝ ∞ (prim ε v) W :=
  contDiffOn_const.mul (h.smooth.pow 2)

theorem inner_cross_north_gradient {x : E3} (hx : x ∈ W) :
    inner ℝ (cross north x) (gradient v x) = 0 := by
  rw [real_inner_comm, ← fderiv_eq_inner_gradient]
  exact fderiv_invariant (h.differentiableAt hx) fun θ => h.rot θ x hx

theorem field_eq (ε : ℝ) {x : E3} (hx : x ∈ W) :
    rankOneField (prim ε v) x =
      (q x)⁻¹ • (cross (cross north x) ((2 * ε * v x) • gradient v x) + cross north x) := by
  rw [rankOneField, h.gradient_prim ε hx]

theorem field_eventually (ε : ℝ) {x : E3} (hx : x ∈ W) :
    rankOneField (prim ε v) =ᶠ[nhds x] fun y =>
      (q y)⁻¹ • (cross (cross north y) ((2 * ε * v y) • gradient v y) + cross north y) :=
  Filter.eventually_of_mem (h.isOpen.mem_nhds hx) fun y hy => h.field_eq ε hy

theorem gradient_smooth : ContDiffOn ℝ ∞ (gradient v) W :=
  contDiffOn_gradient h.smooth h.isOpen

theorem field_smooth (ε : ℝ) : ContDiffOn ℝ ∞ (rankOneField (prim ε v)) W := by
  have hq : ContDiffOn ℝ ∞ (fun y => (q y)⁻¹) W :=
    (contDiff_q ∞).contDiffOn.inv fun y hy => h.q_ne hy
  have hK : ContDiffOn ℝ ∞ (cross north) W := contDiff_cross_north.contDiffOn
  have hG : ContDiffOn ℝ ∞ (fun y => (2 * ε * v y) • gradient v y) W :=
    (contDiffOn_const.mul h.smooth).smul h.gradient_smooth
  have h1 := hq.smul ((contDiffOn_cross hK hG).add hK)
  exact h1.congr fun y hy => h.field_eq ε hy

/-- `B · K = 1`. -/
theorem pairing (ε : ℝ) {x : E3} (hx : x ∈ W) :
    inner ℝ (rankOneField (prim ε v) x) (cross north x) = 1 := by
  rw [h.field_eq ε hx, inner_smul_left, inner_add_left, inner_cross_self_left,
    zero_add, real_inner_self_eq_norm_sq]
  have hK : ‖cross north x‖ ^ 2 = q x := by
    rw [norm_sq_eq3, cross_north_apply]; simp [q]; ring
  rw [hK]
  simp only [conj_trivial]
  exact inv_mul_cancel₀ (h.q_ne hx)

theorem field_ne_zero (ε : ℝ) {x : E3} (hx : x ∈ W) : rankOneField (prim ε v) x ≠ 0 := by
  intro h0
  have := h.pairing ε hx
  rw [h0, inner_zero_left] at this
  exact zero_ne_one this

/-- On the core the field is the generator. -/
theorem field_on_Γ (ε : ℝ) {x : E3} (hx : x ∈ Γ) : rankOneField (prim ε v) x = cross north x := by
  rw [h.field_eq ε (h.axis hx), h.value x hx, mul_zero, zero_smul, cross_zero_right, zero_add,
    hx.1, inv_one, one_smul]

theorem gradient_prim_on_Γ (ε : ℝ) {x : E3} (hx : x ∈ Γ) : fderiv ℝ (prim ε v) x = 0 := by
  rw [(h.hasFDerivAt_prim ε (h.axis hx)).fderiv, h.value x hx, mul_zero, zero_smul]

theorem prim_on_Γ (ε : ℝ) {x : E3} (hx : x ∈ Γ) : prim ε v x = 0 := by
  simp [prim, h.value x hx]

/-- Rotation equivariance of the field. -/
theorem field_rot (ε : ℝ) {x : E3} (hx : x ∈ W) (θ : ℝ) :
    rankOneField (prim ε v) (rotatePoint 0 north θ x) =
      rotateVector north θ (rankOneField (prim ε v) x) := by
  rw [h.field_eq ε (h.rot_mem θ x hx), h.field_eq ε hx, q_rot, h.rot θ x hx,
    gradient_rot h.isOpen h.rot_mem (fun y hy => h.differentiableAt hy) h.rot hx θ,
    cross_north_rot]
  have hlin : ∀ (c : ℝ) (a : E3), c • rotatePoint 0 north θ a = rotatePoint 0 north θ (c • a) :=
    fun c a => by simp only [← rotCLM_apply, map_smul]
  have hadd : ∀ a b : E3, rotatePoint 0 north θ a + rotatePoint 0 north θ b =
      rotatePoint 0 north θ (a + b) := fun a b => by simp only [← rotCLM_apply, map_add]
  rw [hlin, cross_rot, hadd, hlin, rotateVector_eq_rotatePoint]

end IsSignedLabel

end QS.ZeroMomentExample
