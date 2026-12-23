module

public import QS.Defs.CoreAction
public import QS.Defs.FillingExamples
public import QS.Defs.NormalJets
public import QS.Defs.Rotation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Two rank-one examples with different kernel directions. See `statements/PrimitiveRanks.md`. -/

@[expose] public section

namespace QS.FillingExample

noncomputable section

/-- The vertical quadratic, with a radial quartic on the midplane. -/
def verticalPrimitive (x : E3) : ℝ :=
  let t := q x
  let z := x 2
  (t - 1) ^ 4 + (t / 2 - 24 * t * (t - 1) ^ 2) * z ^ 2 +
    (48 * t ^ 2 - 32 * t) * z ^ 4 - 64 * t * z ^ 6 / 5

/-- The radial quadratic, with a vertical quartic on the unit cylinder. -/
def radialPrimitive (x : E3) : ℝ :=
  let t := q x
  let z := x 2
  (t - 1) ^ 2 / 8 + (3 / 2) * ((t ^ 2 / 2 + t) * Real.log t - 5 * t ^ 2 / 4 + t + 1 / 4) -
    3 * (t * Real.log t - t + 1) * z ^ 2 + z ^ 4

/-- Unit pairing with the rotation and primitive Ψ on q > 0. -/
def rankOneField (Ψ : E3 → ℝ) (x : E3) : E3 :=
  let K := cross north x
  (q x)⁻¹ • (cross K (gradient Ψ x) + K)

/-- A small solid on which the example satisfies the rank-one core conditions.
The unit vector n(x) spans the image of the axial Hessian. -/
def HasRankOneFilling (Ψ : E3 → ℝ) (n : E3 → E3) (p₀ : ℝ) : Prop :=
  let B := rankOneField Ψ
  let p := fun x => p₀ - Ψ x
  ∃ (W : Set E3) (b : ℝ), 0 < b ∧ (∀ x ∈ W, 0 < q x) ∧
    IsAngularFilling W Γ B p Ψ (Set.Ioo 0 b) ∧
    HasCoreData W Γ B p Ψ (Set.Ioo 0 b) (rotatePoint 0 north) (cross north) Ψ
      (fun _ => 1) (fun _ => 1) 1 1 0 ∧
    (∀ x ∈ W \ Γ, fderiv ℝ Ψ x ≠ 0) ∧
    ∀ x ∈ Γ, primitiveRank Ψ x = 1 ∧
      ∀ v : E3, primitiveHessian Ψ x v = inner ℝ v (n x) • n x

end

end QS.FillingExample
