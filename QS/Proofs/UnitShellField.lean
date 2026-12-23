module

public import QS.Proofs.UnitShell
public import QS.Proofs.RotationExampleAction
public import QS.Defs.FlatCollar
import Mathlib.Analysis.SpecialFunctions.Sqrt
import QS.Lib.Vector3

/-! The axisymmetric field of a `UnitShell` in `E3` (axis `north`, centre `0`):
the flux `Ψ = ψ ∘ merid`, the field `B = (K × ∇Ψ + A(Ψ) K)/|K|²` with `K = north × x`, the
pressure `p ∘ Ψ`, and the reference chart `χ (r, m, φ) = lift (Y (r, m)) φ`. -/

@[expose] public section

namespace QS.UnitShell

open FillingExample RotationExample
open scoped ContDiff

noncomputable section

/-- Meridian coordinates `(ρ, z)` of a point. -/
def merid (x : E3) : ℝ × ℝ := (Real.sqrt (q x), x 2)

/-- The point at meridian coordinates `y` and azimuth `φ`. -/
def lift (y : ℝ × ℝ) (φ : ℝ) : E3 := !₂[y.1 * Real.cos φ, y.1 * Real.sin φ, y.2]

variable (S : UnitShell)

/-- The collar in space. -/
def V : Set E3 := merid ⁻¹' S.D

/-- The poloidal flux in space. -/
def Ψ (x : E3) : ℝ := S.ψ (merid x)

/-- The axisymmetric field. -/
def B (x : E3) : E3 :=
  (q x)⁻¹ • (cross (cross north x) (gradient S.Ψ x) + S.A (S.Ψ x) • cross north x)

/-- The pressure. -/
def pres (x : E3) : ℝ := S.p (S.Ψ x)

/-- The reference chart: flux, meridian parameter, azimuth. -/
def χ (u : ℝ × ℝ × ℝ) : E3 := lift (S.Y (u.1, u.2.1)) u.2.2

end

variable {S : UnitShell}

theorem rotationField_north (x : E3) : rotationField 0 north x = cross north x := by
  simp [rotationField]

theorem continuous_merid : Continuous merid :=
  (Real.continuous_sqrt.comp continuous_q).prodMk continuous_coord2

theorem merid_rot (v : ℝ) (x : E3) : merid (rotatePoint 0 north v x) = merid x := by
  simp [merid, q_rot, rotatePoint_apply2]

theorem Ψ_rot (v : ℝ) (x : E3) : S.Ψ (rotatePoint 0 north v x) = S.Ψ x := by
  simp [Ψ, merid_rot]

theorem rot_mem_V {x : E3} (hx : x ∈ S.V) (v : ℝ) : rotatePoint 0 north v x ∈ S.V := by
  simpa [V, Set.mem_preimage, merid_rot] using hx

theorem Valid.q_pos (hS : S.Valid) {x : E3} (hx : x ∈ S.V) : 0 < q x :=
  Real.sqrt_pos.mp (hS.radius _ hx)

theorem Valid.isOpen_V (hS : S.Valid) : IsOpen S.V :=
  hS.open_D.preimage continuous_merid

theorem Valid.mem_J (hS : S.Valid) {y : ℝ × ℝ} (hy : y ∈ S.D) : S.ψ y ∈ S.J := by
  obtain ⟨⟨r, m⟩, hr, rfl⟩ := hy
  rw [hS.level r hr.1 m]
  exact hr.1

theorem pair_apply (T : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) : T (a, b) = a * T (1, 0) + b * T (0, 1) := by
  have e : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem hasFDerivAt_merid {x : E3} (hx : 0 < q x) :
    HasFDerivAt merid
      (((1 / (2 * Real.sqrt (q x))) • lin3 (2 * x 0) (2 * x 1) 0).prod (lin3 0 0 1)) x :=
  ((hasFDerivAt_q x).sqrt hx.ne').prodMk (hasFDerivAt_coord2 x)

theorem Valid.differentiableAt_ψ (hS : S.Valid) {y : ℝ × ℝ} (hy : y ∈ S.D) :
    DifferentiableAt ℝ S.ψ y :=
  (hS.smooth_ψ.contDiffAt (hS.open_D.mem_nhds hy)).differentiableAt (by simp)

/-- The flux has the gradient of the meridian flux, turned into the azimuthal plane. -/
theorem Valid.hasFDerivAt_Ψ (hS : S.Valid) {x : E3} (hx : x ∈ S.V) :
    HasFDerivAt S.Ψ (lin3 (dρ S.ψ (merid x) * x 0 / Real.sqrt (q x))
      (dρ S.ψ (merid x) * x 1 / Real.sqrt (q x)) (dz S.ψ (merid x))) x := by
  have hψ := (hS.differentiableAt_ψ (show merid x ∈ S.D from hx)).hasFDerivAt
  have h := hψ.comp x (hasFDerivAt_merid (hS.q_pos hx))
  have hs : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr (hS.q_pos hx)).ne'
  have e : (fderiv ℝ S.ψ (merid x)).comp
      (((1 / (2 * Real.sqrt (q x))) • lin3 (2 * x 0) (2 * x 1) 0).prod (lin3 0 0 1)) =
      lin3 (dρ S.ψ (merid x) * x 0 / Real.sqrt (q x))
        (dρ S.ψ (merid x) * x 1 / Real.sqrt (q x)) (dz S.ψ (merid x)) := by
    apply lin3_ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smul_apply, lin3_apply, smul_eq_mul]
    rw [pair_apply]
    simp only [dρ, dz]
    field_simp
    ring
  rw [← e]
  exact h

theorem Valid.gradient_Ψ (hS : S.Valid) {x : E3} (hx : x ∈ S.V) :
    gradient S.Ψ x = !₂[dρ S.ψ (merid x) * x 0 / Real.sqrt (q x),
      dρ S.ψ (merid x) * x 1 / Real.sqrt (q x), dz S.ψ (merid x)] :=
  gradient_of_lin3 (hS.hasFDerivAt_Ψ hx)

theorem Valid.contDiffOn_Ψ (hS : S.Valid) : ContDiffOn ℝ ∞ S.Ψ S.V := by
  intro x hx
  have hm : ContDiffAt ℝ ∞ merid x :=
    ((contDiff_q ∞).contDiffAt.sqrt (hS.q_pos hx).ne').prodMk (contDiff_coord ∞ 2).contDiffAt
  have hψ : ContDiffAt ℝ ∞ S.ψ (merid x) := hS.smooth_ψ.contDiffAt (hS.open_D.mem_nhds hx)
  exact (hψ.comp x hm).contDiffWithinAt

theorem Valid.contDiffOn_B (hS : S.Valid) : ContDiffOn ℝ ∞ S.B S.V := by
  have hK : ContDiffOn ℝ ∞ (cross north) S.V := contDiff_cross_north.contDiffOn
  have hG := contDiffOn_gradient hS.contDiffOn_Ψ hS.isOpen_V
  have hA : ContDiffOn ℝ ∞ (fun x => S.A (S.Ψ x)) S.V :=
    hS.smooth_A.comp hS.contDiffOn_Ψ (fun x hx => hS.mem_J hx)
  have hqi : ContDiffOn ℝ ∞ (fun x => (q x)⁻¹) S.V :=
    (contDiff_q ∞).contDiffOn.inv (fun x hx => (hS.q_pos hx).ne')
  exact hqi.smul ((contDiffOn_cross hK hG).add (hA.smul hK))

theorem Valid.contDiffOn_pres (hS : S.Valid) : ContDiffOn ℝ ∞ S.pres S.V :=
  hS.smooth_p.comp hS.contDiffOn_Ψ (fun x hx => hS.mem_J hx)

/-- `|∇Ψ|² = ψ_ρ² + ψ_z²` and `∇Ψ ⊥ K`. -/
theorem Valid.gradient_props (hS : S.Valid) {x : E3} (hx : x ∈ S.V) :
    ‖gradient S.Ψ x‖ ^ 2 = S.gradSq (merid x) ∧
      inner ℝ (gradient S.Ψ x) (cross north x) = 0 := by
  have hq := hS.q_pos hx
  have hr : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt hq.le
  have hr0 : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hqx : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [hS.gradient_Ψ hx, norm_sq_eq3, inner_eq3, cross_north_apply, gradSq]
  simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  constructor
  · rw [div_pow, div_pow, mul_pow, mul_pow, hr]
    field_simp
    rw [hqx]
    ring
  · field_simp
    ring

/-- The components of the field. -/
theorem Valid.B_eq (hS : S.Valid) {x : E3} (hx : x ∈ S.V) :
    S.B x = !₂[(x 0 * dz S.ψ (merid x) - S.A (S.Ψ x) * x 1) / q x,
      (x 1 * dz S.ψ (merid x) + S.A (S.Ψ x) * x 0) / q x,
      -(dρ S.ψ (merid x) / Real.sqrt (q x))] := by
  have hq := hS.q_pos hx
  have hr0 : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hqx : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [UnitShell.B, hS.gradient_Ψ hx, cross_north_apply]
  apply ext3 <;>
    simp only [PiLp.smul_apply, PiLp.add_apply, cross_apply0, cross_apply1, cross_apply2,
      vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2, smul_eq_mul]
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    rw [hqx]
    ring

theorem Valid.pairing_B (hS : S.Valid) {x : E3} (hx : x ∈ S.V) :
    angularPairing S.B (rotationField 0 north) x = S.A (S.Ψ x) := by
  have hq := hS.q_pos hx
  have hqx : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [angularPairing, rotationField_north, hS.B_eq hx, cross_north_apply, inner_eq3]
  simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  field_simp
  rw [hqx]
  ring

theorem Valid.unit_at (hS : S.Valid) {x : E3} (hx : x ∈ S.V) :
    dρ S.ψ (merid x) ^ 2 + dz S.ψ (merid x) ^ 2 + S.A (S.Ψ x) ^ 2 = q x := by
  have h := hS.unit _ hx
  rw [gradSq, show (merid x).1 = Real.sqrt (q x) from rfl, Real.sq_sqrt (hS.q_pos hx).le] at h
  exact h

theorem Valid.strength_B (hS : S.Valid) {x : E3} (hx : x ∈ S.V) : strengthSq S.B x = 1 := by
  have hq := hS.q_pos hx
  have hr : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt hq.le
  have hqx : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have hu := hS.unit_at hx
  rw [strengthSq, hS.B_eq hx, norm_sq_eq3]
  simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  have e1 : ((x 0 * dz S.ψ (merid x) - S.A (S.Ψ x) * x 1) / q x) ^ 2 +
      ((x 1 * dz S.ψ (merid x) + S.A (S.Ψ x) * x 0) / q x) ^ 2 =
      (dz S.ψ (merid x) ^ 2 + S.A (S.Ψ x) ^ 2) / q x := by
    field_simp
    rw [hqx]
    ring
  have e2 : (-(dρ S.ψ (merid x) / Real.sqrt (q x))) ^ 2 = dρ S.ψ (merid x) ^ 2 / q x := by
    rw [neg_sq, div_pow, hr]
  rw [e1, e2, ← add_div, div_eq_one_iff_eq hq.ne']
  linarith

theorem Valid.B_ne_zero (hS : S.Valid) {x : E3} (hx : x ∈ S.V) : S.B x ≠ 0 := by
  intro h
  have := hS.pairing_B hx
  simp only [angularPairing, h, inner_zero_left] at this
  exact hS.pairing _ (hS.mem_J hx) this.symm

theorem Valid.tangent_B (hS : S.Valid) {x : E3} (hx : x ∈ S.V) :
    inner ℝ (S.B x) (gradient S.Ψ x) = 0 := by
  have hq := hS.q_pos hx
  have hr0 : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hqx : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [hS.B_eq hx, hS.gradient_Ψ hx, inner_eq3]
  simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  field_simp
  rw [hqx]
  ring

theorem Valid.primitive (hS : S.Valid) :
    IsActionPrimitive S.V S.B (rotationField 0 north) S.Ψ where
  smooth := hS.contDiffOn_Ψ
  gradient_eq x hx := by
    have hq := hS.q_pos hx
    have hr0 : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have hqx : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
    rw [hS.gradient_Ψ hx, rotationField_north, hS.B_eq hx, cross_north_apply]
    apply ext3 <;>
      simp only [cross_apply0, cross_apply1, cross_apply2, vec3_apply0, vec3_apply1, vec3_apply2,
        fin3_apply0, fin3_apply1, fin3_apply2]
    · field_simp
      ring
    · field_simp
      ring
    · field_simp
      rw [hqx]
      ring

theorem Valid.B_rot (hS : S.Valid) {x : E3} (hx : x ∈ S.V) (v : ℝ) :
    S.B (rotatePoint 0 north v x) = rotateVector north v (S.B x) := by
  have hq := hS.q_pos hx
  rw [hS.B_eq (rot_mem_V hx v), hS.B_eq hx, rotateVector_north, merid_rot, Ψ_rot, q_rot]
  apply ext3 <;>
    simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2,
      rotatePoint_apply0, rotatePoint_apply1,
      rotatePoint_apply2]
  · field_simp
    ring
  · field_simp
    ring

theorem Valid.lieForm_B (hS : S.Valid) {x : E3} (hx : x ∈ S.V) (ξ : E3) :
    lieMagneticForm S.B (rotationField 0 north) x ξ = 0 := by
  have e : rotationField 0 north = cross north := funext rotationField_north
  have hB : DifferentiableAt ℝ S.B x :=
    (hS.contDiffOn_B.contDiffAt (hS.isOpen_V.mem_nhds hx)).differentiableAt (by simp)
  rw [lieMagneticForm, e, fderiv_equivariant hB (fun v => hS.B_rot hx v), fderiv_cross_north,
    inner_eq3, inner_eq3, cross_north_apply, cross_north_apply]
  simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  ring

end QS.UnitShell
