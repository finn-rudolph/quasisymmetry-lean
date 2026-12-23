module

public import QS.Proofs.FillingExampleResonant
public import QS.Defs.AngularAction
import QS.Proofs.RegularActionAlgebra
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The actual rotation `Φ_v = rotatePoint 0 north v` about the vertical axis and its generator
`K x = e_z × x` (`statements/RegularAngularAction.md`, Witness; `statements/AngularDefect.md`,
Witnesses).

On any rotation-invariant set off the vertical axis:
* `isFreeCircleAction_rot`: a smooth free circle action of exact period `2π`;
* `hasFDerivAt_rot`, `det_rotCLM`: `DΦ_v` is the linear rotation, of determinant one;
* `divergence_cross_north`: `div K = 0`;
* `fderiv_invariant`: a rotation-invariant scalar has `K f = 0`;
* for a rotation-equivariant field `B(Φ_v x) = R_v B(x)`: `fderiv_equivariant`
  (`DB K = e_z × B`, i.e. `[K, B] = 0`), `strengthSq_equivariant`, `field_invariant_rot`. -/

@[expose] public section

namespace QS.RotationExample

open Real FillingExample
open scoped ContDiff

noncomputable section

/-! ### Coordinates -/

/-- The generator `e_z × x`. -/
theorem cross_north_apply (x : E3) : cross north x = !₂[-x 1, x 0, 0] := by
  apply ext3 <;> simp [north, cross_apply0, cross_apply1, cross_apply2]

theorem rotateVector_eq_rotatePoint (v : ℝ) (y : E3) :
    rotateVector north v y = rotatePoint 0 north v y := by
  simp [rotatePoint]

theorem rotatePoint_apply0 (v : ℝ) (x : E3) :
    rotatePoint 0 north v x 0 = cos v * x 0 - sin v * x 1 := by
  rw [rotatePoint_north]; simp

theorem rotatePoint_apply1 (v : ℝ) (x : E3) :
    rotatePoint 0 north v x 1 = sin v * x 0 + cos v * x 1 := by
  rw [rotatePoint_north]; simp

theorem rotatePoint_apply2 (v : ℝ) (x : E3) : rotatePoint 0 north v x 2 = x 2 := by
  rw [rotatePoint_north]; simp

theorem rot_zero (x : E3) : rotatePoint 0 north 0 x = x := by
  apply ext3 <;> simp [rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2]

theorem rot_add (v w : ℝ) (x : E3) :
    rotatePoint 0 north (v + w) x = rotatePoint 0 north v (rotatePoint 0 north w x) := by
  apply ext3 <;> simp only [rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2, cos_add,
    sin_add] <;> ring

theorem norm_rot (v : ℝ) (y : E3) : ‖rotatePoint 0 north v y‖ = ‖y‖ := by
  have h : ‖rotatePoint 0 north v y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq3, norm_sq_eq3, rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2]
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * sin_sq_add_cos_sq v
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem cross_north_eq_zero_iff (x : E3) : cross north x = 0 ↔ q x = 0 := by
  rw [cross_north_apply, vec3_eq_zero_iff]
  constructor
  · rintro ⟨h1, h0, -⟩
    have : x 1 = 0 := by linarith
    simp [q, this, h0]
  · intro h
    have h0 : x 0 = 0 := by unfold q at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by unfold q at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact ⟨by rw [h1]; ring, h0, rfl⟩

/-! ### The linear rotation and its determinant -/

/-- The rotation of vectors as a linear map. -/
def rotLin (v : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun y := rotatePoint 0 north v y
  map_add' y z := by
    apply ext3 <;> simp only [rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2,
      PiLp.add_apply] <;> ring
  map_smul' c y := by
    apply ext3 <;> simp only [rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2,
      PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

/-- The rotation of vectors as a continuous linear map. -/
def rotCLM (v : ℝ) : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap (rotLin v)

theorem rotCLM_apply (v : ℝ) (y : E3) : rotCLM v y = rotatePoint 0 north v y := rfl

theorem rot_eq_rotCLM (v : ℝ) : rotatePoint 0 north v = rotCLM v := rfl

theorem hasFDerivAt_rot (v : ℝ) (x : E3) :
    HasFDerivAt (rotatePoint 0 north v) (rotCLM v) x := by
  rw [rot_eq_rotCLM]; exact (rotCLM v).hasFDerivAt

theorem fderiv_rot (v : ℝ) (x : E3) : fderiv ℝ (rotatePoint 0 north v) x = rotCLM v :=
  (hasFDerivAt_rot v x).fderiv

/-- The rotation preserves oriented volume. -/
theorem det_rotCLM (v : ℝ) : LinearMap.det (rotCLM v).toLinearMap = 1 := by
  have h := RegularAction.triple_map (rotCLM v) !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1]
  simp only [rotCLM_apply, inner_eq3, cross_apply0, cross_apply1, cross_apply2,
    rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2, fin3_apply0, fin3_apply1,
    fin3_apply2] at h
  have e : (1 : ℝ) = cos v * cos v + sin v * sin v := by
    linear_combination -(sin_sq_add_cos_sq v)
  linear_combination -h - e

/-! ### Smoothness and velocity -/

theorem contDiff_rot : ContDiff ℝ ∞ (Function.uncurry (rotatePoint 0 north)) := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × E3 => cos p.1 := contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × E3 => sin p.1 := contDiff_sin.comp contDiff_fst
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 i := fun i =>
    (contDiff_coord ∞ i).comp contDiff_snd
  have e : Function.uncurry (rotatePoint 0 north) = fun p : ℝ × E3 =>
      (!₂[cos p.1 * p.2 0 - sin p.1 * p.2 1, sin p.1 * p.2 0 + cos p.1 * p.2 1, p.2 2] : E3) :=
    funext fun p => rotatePoint_north p.1 p.2
  rw [e, contDiff_piLp]
  intro i
  fin_cases i
  · simpa using (hc.mul (hx 0)).sub (hs.mul (hx 1))
  · simpa using (hs.mul (hx 0)).add (hc.mul (hx 1))
  · simpa using hx 2

theorem contDiff_cross_north : ContDiff ℝ ∞ (cross north) := by
  have e : cross north = fun x : E3 => (!₂[-x 1, x 0, 0] : E3) := funext cross_north_apply
  rw [e, contDiff_piLp]
  intro i
  fin_cases i
  · simpa using (contDiff_coord ∞ 1).neg
  · simpa using contDiff_coord ∞ 0
  · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : E3 => (0 : ℝ))

/-- The velocity of an orbit is the generator. -/
theorem hasDerivAt_rot (x : E3) (v : ℝ) :
    HasDerivAt (fun w => rotatePoint 0 north w x) (cross north (rotatePoint 0 north v x)) v := by
  have e : (fun w => rotatePoint 0 north w x) = fun w =>
      (!₂[cos w * x 0 - sin w * x 1, sin w * x 0 + cos w * x 1, x 2] : E3) :=
    funext fun w => rotatePoint_north w x
  rw [e]
  have h := hasDerivAt_vec3 (((hasDerivAt_cos v).mul_const (x 0)).sub
      ((hasDerivAt_sin v).mul_const (x 1)))
    (((hasDerivAt_sin v).mul_const (x 0)).add ((hasDerivAt_cos v).mul_const (x 1)))
    (hasDerivAt_const v (x 2))
  refine h.congr_deriv ?_
  rw [cross_north_apply]
  apply ext3 <;> simp [rotatePoint_apply0, rotatePoint_apply1] <;> ring

/-- `Φ_v x = x` exactly for `v ∈ 2πℤ`, off the vertical axis. -/
theorem rot_eq_self_iff {x : E3} (hq : q x ≠ 0) (v : ℝ) :
    rotatePoint 0 north v x = x ↔ SameAngle v 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun y : E3 => y 0) h
    have h1 := congrArg (fun y : E3 => y 1) h
    simp only [rotatePoint_apply0, rotatePoint_apply1] at h0 h1
    set c := cos v - 1
    have hc0 : (c ^ 2 + sin v ^ 2) * x 0 = 0 := by
      linear_combination c * h0 + sin v * h1
    have hc1 : (c ^ 2 + sin v ^ 2) * x 1 = 0 := by
      linear_combination c * h1 - sin v * h0
    have hcs : c ^ 2 + sin v ^ 2 = 0 := by
      by_contra hne
      apply hq
      have e0 : x 0 = 0 := (mul_eq_zero.1 hc0).resolve_left hne
      have e1 : x 1 = 0 := (mul_eq_zero.1 hc1).resolve_left hne
      simp [q, e0, e1]
    have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg (sin v)]
    have hs : sin v = 0 := by nlinarith [sq_nonneg c, sq_nonneg (sin v)]
    exact sameAngle_of_cos_sin (by rw [cos_zero]; linarith) (by rw [sin_zero, hs])
  · intro h
    have hc := cos_eq_of_sameAngle h
    have hs := sin_eq_of_sameAngle h
    rw [cos_zero] at hc
    rw [sin_zero] at hs
    apply ext3 <;> simp [rotatePoint_apply0, rotatePoint_apply1, rotatePoint_apply2, hc, hs]

/-- **The rotation is a smooth free circle action** on every rotation-invariant set off the
vertical axis. -/
theorem isFreeCircleAction_rot {V : Set E3}
    (hV : ∀ v : ℝ, ∀ x ∈ V, rotatePoint 0 north v x ∈ V) (hq : ∀ x ∈ V, q x ≠ 0) :
    IsFreeCircleAction V (rotatePoint 0 north) (cross north) where
  smooth := contDiff_rot.contDiffOn
  generator_smooth := contDiff_cross_north.contDiffOn
  nonzero x hx := fun h => hq x hx ((cross_north_eq_zero_iff x).1 h)
  image_eq v := image_rot_of_invariant hV v
  zero x _ := rot_zero x
  add x _ v w := rot_add v w x
  free x hx v := rot_eq_self_iff (hq x hx) v
  velocity x _ v := hasDerivAt_rot x v

/-- `div K = 0`. -/
theorem divergence_cross_north (x : E3) : divergence (cross north) x = 0 := by
  have e : cross north = fun y : E3 => (!₂[-y 1, y 0, 0] : E3) := funext cross_north_apply
  rw [e, divergence_vec3 (d3_neg (hasFDerivAt_coord1 x)) (hasFDerivAt_coord0 x)
    (hasFDerivAt_lin3_const 0 x)]
  ring

/-- The derivative of the linear generator. -/
theorem fderiv_cross_north (x w : E3) : fderiv ℝ (cross north) x w = cross north w := by
  -- `cross north` is linear: identify it with a continuous linear map
  let L : E3 →ₗ[ℝ] E3 :=
    { toFun := cross north
      map_add' := fun a b => by
        rw [cross_north_apply, cross_north_apply, cross_north_apply]
        apply ext3 <;> simp only [PiLp.add_apply, fin3_apply0, fin3_apply1, fin3_apply2] <;> ring
      map_smul' := fun c a => by
        rw [cross_north_apply, cross_north_apply]
        apply ext3 <;> simp }
  have e : cross north = LinearMap.toContinuousLinearMap L := rfl
  rw [e, ContinuousLinearMap.fderiv]

/-! ### Invariant scalars and equivariant fields -/

/-- A rotation-invariant scalar is annihilated by the generator. -/
theorem fderiv_invariant {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hinv : ∀ v : ℝ, f (rotatePoint 0 north v x) = f x) : fderiv ℝ f x (cross north x) = 0 := by
  have hd : HasDerivAt (fun w => rotatePoint 0 north w x) (cross north x) 0 := by
    simpa only [rot_zero] using hasDerivAt_rot x 0
  have hf' : HasFDerivAt f (fderiv ℝ f x) (rotatePoint 0 north 0 x) := by
    rw [rot_zero]; exact hf.hasFDerivAt
  have h1 : HasDerivAt (fun w => f (rotatePoint 0 north w x)) (fderiv ℝ f x (cross north x)) 0 :=
    hf'.comp_hasDerivAt (0 : ℝ) hd
  have h2 : HasDerivAt (fun w => f (rotatePoint 0 north w x)) 0 0 := by
    simp only [hinv]; exact hasDerivAt_const 0 (f x)
  exact h1.unique h2

/-- **Equivariance gives `DB K = e_z × B`,** hence `[K, B] = 0`. -/
theorem fderiv_equivariant {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x)
    (hrot : ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x)) :
    fderiv ℝ B x (cross north x) = cross north (B x) := by
  have hd : HasDerivAt (fun w => rotatePoint 0 north w x) (cross north x) 0 := by
    simpa only [rot_zero] using hasDerivAt_rot x 0
  have hB' : HasFDerivAt B (fderiv ℝ B x) (rotatePoint 0 north 0 x) := by
    rw [rot_zero]; exact hB.hasFDerivAt
  have h1 : HasDerivAt (fun w => B (rotatePoint 0 north w x)) (fderiv ℝ B x (cross north x)) 0 :=
    hB'.comp_hasDerivAt (0 : ℝ) hd
  have h2 : HasDerivAt (fun w => B (rotatePoint 0 north w x)) (cross north (B x)) 0 := by
    simp only [hrot, rotateVector_eq_rotatePoint]
    simpa only [rot_zero] using hasDerivAt_rot (B x) 0
  exact h1.unique h2

theorem lieBracket_equivariant {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x)
    (hrot : ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x)) :
    VectorField.lieBracket ℝ (cross north) B x = 0 := by
  rw [VectorField.lieBracket, fderiv_equivariant hB hrot, fderiv_cross_north, sub_self]

theorem strengthSq_equivariant {B : E3 → E3} {x : E3}
    (hrot : ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x)) (v : ℝ) :
    strengthSq B (rotatePoint 0 north v x) = strengthSq B x := by
  simp only [strengthSq, hrot, rotateVector_eq_rotatePoint, norm_rot]

theorem field_invariant_rot {B : E3 → E3} {x : E3}
    (hrot : ∀ v : ℝ, B (rotatePoint 0 north v x) = rotateVector north v (B x)) (v : ℝ) :
    fderiv ℝ (rotatePoint 0 north v) x (B x) = B (rotatePoint 0 north v x) := by
  rw [fderiv_rot, rotCLM_apply, hrot, rotateVector_eq_rotatePoint]

/-- The vertical rotation preserves volume (the `volume_invariant` clause). -/
theorem det_fderiv_rot (v : ℝ) (x : E3) :
    LinearMap.det (fderiv ℝ (rotatePoint 0 north v) x).toLinearMap = 1 := by
  rw [fderiv_rot, det_rotCLM]

end

end QS.RotationExample
