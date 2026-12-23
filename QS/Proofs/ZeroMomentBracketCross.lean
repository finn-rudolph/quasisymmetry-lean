module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Tactic.Ring

/-! Cross product calculus on `E3` for the bracket `[T, V]`.

General identities used in `ZeroHessianMoments`.
* `crossBilin`: the cross product as a continuous bilinear map, with `crossBilin_apply`;
* `hasFDerivAt_cross`, `differentiableAt_cross`, `fderiv_cross_apply`: the Leibniz rule
  `d(a × b)(v) = a'(v) × b + a × b'(v)` for maps from any real normed space;
* `inner_cross_cycle`: `⟨a × b, c⟩ = ⟨b, c × a⟩`;
* `inner_cross_trace`: for every linear `D` on `ℝ³`,
  `⟨D(a × b), c⟩ + ⟨D(c × a), b⟩ + ⟨a, D(b × c)⟩ = tr D · ⟨a × b, c⟩` (the trace is the
  derivative of the determinant); with `a = T`, `⟨T, D ·⟩ = 0` this is the planar identity
  `J Aᵀ + A J = (tr A) J` on `T^⊥`;
* `trace_eq_divergence`: the trace of `DX(x)` in the standard basis is `div X (x)`. -/

public section

namespace QS.ZeroMoment

/-- The cross product as a continuous bilinear map. -/
noncomputable def crossBilin : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ cross cross_add_left' cross_smul_left' cross_add_right' cross_smul_right')

@[simp] theorem crossBilin_apply (u v : E3) : crossBilin u v = cross u v := by
  simp [crossBilin]

section Leibniz

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {a b : H → E3} {x : H}

/-- Leibniz rule for the cross product of two maps. -/
theorem hasFDerivAt_cross {a' b' : H →L[ℝ] E3} (ha : HasFDerivAt a a' x)
    (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun y => cross (a y) (b y))
      (crossBilin.precompR H (a x) b' + crossBilin.precompL H a' (b x)) x := by
  have h := crossBilin.hasFDerivAt_of_bilinear ha hb
  simpa only [crossBilin_apply] using h

theorem differentiableAt_cross (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun y => cross (a y) (b y)) x :=
  (hasFDerivAt_cross ha.hasFDerivAt hb.hasFDerivAt).differentiableAt

theorem fderiv_cross_apply (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : H) :
    fderiv ℝ (fun y => cross (a y) (b y)) x v =
      cross (fderiv ℝ a x v) (b x) + cross (a x) (fderiv ℝ b x v) := by
  rw [(hasFDerivAt_cross ha.hasFDerivAt hb.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, crossBilin_apply]
  rw [add_comm]

end Leibniz

/-- `⟨a × b, c⟩ = ⟨b, c × a⟩`. -/
theorem inner_cross_cycle (a b c : E3) : inner ℝ (cross a b) c = inner ℝ b (cross c a) := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring

/-- The trace of a linear map as the derivative of the determinant:
`⟨D(a × b), c⟩ + ⟨D(c × a), b⟩ + ⟨a, D(b × c)⟩ = tr D · ⟨a × b, c⟩`. -/
theorem inner_cross_trace (D : E3 →L[ℝ] E3) (a b c : E3) :
    inner ℝ (D (cross a b)) c + inner ℝ (D (cross c a)) b + inner ℝ a (D (cross b c)) =
      (D (EuclideanSpace.single 0 1) 0 + D (EuclideanSpace.single 1 1) 1 +
        D (EuclideanSpace.single 2 1) 2) * inner ℝ (cross a b) c := by
  simp only [inner_eq_sum3, E3.endo_apply_eq D (cross a b), E3.endo_apply_eq D (cross c a),
    E3.endo_apply_eq D (cross b c), cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The trace of `DX(x)` in the standard basis is the divergence. -/
theorem trace_eq_divergence (X : E3 → E3) (x : E3) :
    fderiv ℝ X x (EuclideanSpace.single 0 1) 0 + fderiv ℝ X x (EuclideanSpace.single 1 1) 1 +
      fderiv ℝ X x (EuclideanSpace.single 2 1) 2 = divergence X x := by
  rw [divergence_eq_sum3]; rfl

end QS.ZeroMoment
