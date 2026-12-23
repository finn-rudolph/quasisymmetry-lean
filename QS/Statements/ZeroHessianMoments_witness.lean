module

public import QS.Defs.PhysicalMoments
public import QS.Defs.RankExamples

@[expose] public section

namespace QS

open FillingExample
open scoped ContDiff

/-- Rotational fillings of either sign have two nonzero means at shear one.
The field formula in `RankExamples` applies to any rotation-invariant primitive.
See `statements/ZeroHessianMoments.md`. -/
def ZeroHessianMoments_witness : Prop :=
  ∀ p₀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∃ (W : Set E3) (b : ℝ) (v : E3 → ℝ),
      let Ψ := fun x => ε * v x ^ 2
      let B := rankOneField Ψ
      let p := fun x => p₀ - 32 * v x ^ 3 / 3
      let η : ℝ → E3 := fun l => !₂[Real.cos l, Real.sin l, 0]
      0 < b ∧ (∀ x ∈ W, 0 < q x) ∧ ContDiffOn ℝ ∞ v W ∧
      IsAngularFilling W Γ B p v (Set.Ioo 0 b) ∧
      HasCoreData W Γ B p v (Set.Ioo 0 b) (rotatePoint 0 north) (cross north) Ψ
        (fun _ => 1) (fun t => 2 * ε * t) 1 1 0 ∧
      HasPrimitiveSignature Γ (cross north) Ψ 0 ε ∧
      IsClosedCurve η (2 * Real.pi) ∧ Set.range η = Γ ∧ (∀ l, deriv η l = B (η l)) ∧
      HasPhysicalMoments B Ψ η (2 * Real.pi) 1 (1 / 4) 0 0 (fun _ => 1)
        (4 * ε) (-4 * ε) (4 * ε) (-2 * ε) (4 / 3 * ε) (-ε) ε

end QS
