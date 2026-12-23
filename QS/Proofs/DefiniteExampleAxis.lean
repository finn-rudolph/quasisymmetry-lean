module

public import QS.Proofs.DefiniteExampleField
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.CoreExampleSigned
import QS.Proofs.DefiniteDiskScale
import QS.Proofs.ZeroCircleScale
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The radius-two axis. The unit circle of the filling examples is dilated
by two and traversed at angular velocity two. Its radial position vector
and the vertical unit vector diagonalize the primitive Hessian. -/

public section

namespace QS.DefiniteExample

open FillingExample RotationExample CoreExample

variable {x : E3} {ε : ℝ}

/-! ### Magnetic period and rotation orbit -/

theorem axis_doubled :
    Γ = (fun y : E3 => (2 : ℝ) • y) '' FillingExample.Γ := by
  ext y
  constructor
  · rintro ⟨hq, hz⟩
    refine ⟨(1 / 2 : ℝ) • y, ⟨?_, ?_⟩, ?_⟩
    · simp only [q, PiLp.smul_apply, smul_eq_mul] at hq ⊢
      linear_combination hq / 4
    · simp [hz]
    · norm_num [smul_smul]
  · rintro ⟨z, ⟨hq, hz⟩, rfl⟩
    constructor
    · simp only [q, PiLp.smul_apply, smul_eq_mul] at hq ⊢
      linear_combination 4 * hq
    · simp [hz]

theorem orbit_axis (hx : x ∈ Γ) : Set.range (fun v => rotatePoint 0 north v x) = Γ := by
  rw [axis_doubled] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← range_rot_Γ hy, ← Set.range_comp]
  simp only [rot_eq_rotCLM, map_smul, Function.comp_def]

theorem magnetic_axis (ε : ℝ) : IsMagneticAxis U Γ (field ε) := by
  obtain ⟨_, γ, L, hγ, hr, hd⟩ :=
    isMagneticAxis_W (B := cross north) (Set.Subset.refl FillingExample.Γ) (fun _ _ => rfl)
  have hc := DefiniteDisk.isClosedCurve_smul (e := 2) (by norm_num) hγ
  have hr' : Set.range ((2 : ℝ) • γ) = Γ := by
    rw [axis_doubled, ← hr, ← Set.range_comp]
    rfl
  refine ⟨axis_subset, fun t => ((2 : ℝ) • γ) (2 * t), L / 2,
    DefiniteDisk.isClosedCurve_comp_mul (by norm_num) hc,
    (ZeroCircle.range_comp_mul (by norm_num : (2 : ℝ) ≠ 0) _).trans hr', fun t => ?_⟩
  have hx : ((2 : ℝ) • γ) (2 * t) ∈ Γ := hr' ▸ Set.mem_range_self _
  dsimp only
  rw [deriv_comp_mul_left, deriv_const_smul_field, hd, field_axis ε hx,
    Pi.smul_apply, cross_smul_right']

theorem axis_ne_zero (hx : x ∈ Γ) : x ≠ 0 := by
  intro he
  have h := hx.1
  norm_num [he, q] at h

theorem axis_norm (hx : x ∈ Γ) : ‖x‖ ^ 2 = 4 := by
  have hn : ‖x‖ ^ 2 = q x + x 2 ^ 2 := norm_sq_eq3 x
  simpa only [hx.1, hx.2, zero_pow two_ne_zero, add_zero] using hn

theorem axis_strength (ε : ℝ) (hx : x ∈ Γ) : strengthSq (field ε) x = 16 := by
  rw [strengthSq, field_axis ε hx, norm_smul, mul_pow, norm_K, hx.1]
  norm_num

theorem differentiable_field (ε : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ (field ε) x :=
  ((smooth_field ε).contDiffAt (isOpen_U.mem_nhds hx)).differentiableAt (by simp)

theorem acceleration (ε : ℝ) (hx : x ∈ Γ) :
    fderiv ℝ (field ε) x (field ε x) = (-4 : ℝ) • x := by
  have hu := axis_subset hx
  rw [field_axis ε hx, map_smul, fderiv_equivariant (differentiable_field ε hu) (field_rot ε hu),
    field_axis ε hx, cross_smul_right', smul_smul, cross_north_apply, cross_north_apply]
  apply ext3 <;> simp only [PiLp.smul_apply, smul_eq_mul, fin3_apply0, fin3_apply1,
    fin3_apply2, hx.2] <;> ring

theorem curvature (ε : ℝ) (hx : x ∈ Γ) :
    fieldCurvature (field ε) x = (-1 / 4 : ℝ) • x := by
  have hu := axis_subset hx
  have hd := differentiable_field ε hu
  have hF : fderiv ℝ (strengthSq (field ε)) x (cross north x) = 0 :=
    fderiv_invariant hd.hasFDerivAt.norm_sq.differentiableAt
      (strengthSq_equivariant (field_rot ε hu))
  have hz : fderiv ℝ (strengthSq (field ε)) x (field ε x) = 0 := by
    rw [field_axis ε hx, map_smul, hF, smul_zero]
  rw [Axial.fieldCurvature_eq hd (field_ne_zero ε hu) hz, axis_strength ε hx,
    acceleration ε hx, smul_smul]
  norm_num

theorem curved (ε : ℝ) (hx : x ∈ Γ) : 0 < ‖fieldCurvature (field ε) x‖ := by
  rw [curvature ε hx, norm_pos_iff]
  exact smul_ne_zero (by norm_num) (axis_ne_zero hx)

theorem axial (hε : ε = 1 ∨ ε = -1) (p₀ : ℝ) :
    HasAxialStrength Γ (field ε) (fun _ => p₀) 16 := by
  have hx : (!₂[2, 0, 0] : E3) ∈ Γ := ⟨by norm_num [q], by simp⟩
  refine ⟨by norm_num, fun _ hy => axis_strength ε hy, ⟨p₀, fun _ _ => rfl⟩,
    fun _ _ => fderiv_const_apply p₀, fun y hy => ?_, _, hx, curved ε hx⟩
  rw [Axial.gradient_strengthSq_eq (differentiable_field ε (axis_subset hy))
    ((equilibrium hε p₀).balance y (axis_subset hy)) (fderiv_const_apply p₀),
    acceleration ε hy, curvature ε hy]
  module

/-! ### The primitive Hessian on the core -/

theorem hessian (ε : ℝ) (hx : x ∈ Γ) (v : E3) :
    primitiveHessian (ε • s) x v =
      (ε * 8 * inner ℝ v x) • x + (ε * 16 * v 2) • north := by
  have hg : gradient (ε • s) = fun y => ε • gradient s y := funext (grad_signed ε)
  have hR : R x = 0 := by norm_num [R, hx.1, hx.2]
  have h0 := d3_mul (hasFDerivAt_coord0 x) (dR x)
  have h1 := d3_mul (hasFDerivAt_coord1 x) (dR x)
  rw [primitiveHessian, hg, fderiv_smul_apply, show gradient s =
    fun y : E3 => (!₂[y 0 * R y, y 1 * R y, Z y] : E3) from funext grad,
    fderiv_vec3_apply h0 h1 (dZ x), hR, hx.1, hx.2, inner_eq3]
  apply ext3 <;> simp [hx.2, north] <;> ring

theorem axis_rank (hε : ε = 1 ∨ ε = -1) (hx : x ∈ Γ) : primitiveRank (ε • s) x = 2 := by
  have hn : north ≠ 0 := by rw [north, ne_eq, vec3_eq_zero_iff]; simp
  have hi : LinearIndependent ℝ ![x, north] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> simp [hn, axis_ne_zero hx]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [inner_eq3, north, hx.2] at hij ⊢
  refine finrank_range_plane hi (fun v => ⟨_, _, hessian ε hx v⟩)
    ⟨(ε / 32) • x, ?_⟩ ⟨(ε / 16) • north, ?_⟩
  · rw [hessian ε hx, real_inner_smul_left, real_inner_self_eq_norm_sq, axis_norm hx,
      PiLp.smul_apply, hx.2]
    rcases hε with rfl | rfl <;> norm_num
  · have hnx : inner ℝ north x = 0 := by simp [inner_eq3, north, hx.2]
    rw [hessian ε hx, real_inner_smul_left, hnx, PiLp.smul_apply, show north 2 = 1 from rfl]
    rcases hε with rfl | rfl <;> norm_num

theorem signed_form (hε : ε = 1 ∨ ε = -1) (hx : x ∈ Γ) (v : E3) :
    ε * inner ℝ v (primitiveHessian (ε • s) x v) =
      8 * inner ℝ v x ^ 2 + 16 * v 2 ^ 2 := by
  rw [hessian ε hx, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    show inner ℝ v north = v 2 by simp [inner_eq3, north]]
  rcases hε with rfl | rfl <;> ring

theorem signature (hε : ε = 1 ∨ ε = -1) :
    HasPrimitiveSignature Γ (cross north) (ε • s) 2 ε where
  cases := Or.inr (Or.inr rfl)
  sign := hε
  rank := fun _ hx => axis_rank hε hx
  symmetric x hx u v := by
    rw [hessian ε hx, hessian ε hx]
    simp only [inner_add_right, real_inner_smul_right,
      show ∀ v : E3, inner ℝ v north = v 2 by intro v; simp [inner_eq3, north]]
    ring
  tangent x hx := by
    rw [hessian ε hx, inner_cross_self_right, cross_north_apply]
    simp
  semidefinite x hx v := by
    rw [signed_form hε hx]
    positivity
  definite _ x hx v hv hv0 := by
    have hq : x 0 ^ 2 + x 1 ^ 2 = 4 := hx.1
    have hn : inner ℝ v x ^ 2 + inner ℝ v (cross north x) ^ 2 + 4 * v 2 ^ 2 =
        4 * ‖v‖ ^ 2 := by
      rw [inner_eq3, cross_north_apply, inner_eq3, norm_sq_eq3]
      simp only [fin3_apply0, fin3_apply1, fin3_apply2, hx.2]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * hq
    rw [hv] at hn
    rw [signed_form hε hx]
    nlinarith [sq_nonneg (inner ℝ v x), pow_pos (norm_pos_iff.mpr hv0) 2]

end QS.DefiniteExample
