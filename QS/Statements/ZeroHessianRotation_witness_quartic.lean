module

public import QS.Defs.RankExamples
public import QS.Defs.RotationJets

@[expose] public section

namespace QS

open FillingExample
open scoped ContDiff

/-- The primitive has rank zero and a nonzero quartic at every core point.
Here `rankOneField` is the field formula for a rotational primitive of any rank.
See `statements/ZeroHessianRotation.md`. -/
def ZeroHessianRotation_witness_quartic : Prop :=
  ∀ p₀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∃ (W : Set E3) (b : ℝ) (v : E3 → ℝ),
      let Ψ := fun x => ε * v x ^ 2
      let B := rankOneField Ψ
      let p := fun x => p₀ - 32 * v x ^ 3 / 3
      0 < b ∧ (∀ x ∈ W, 0 < q x) ∧ ContDiffOn ℝ ∞ v W ∧
      IsAngularFilling W Γ B p v (Set.Ioo 0 b) ∧
      HasCoreData W Γ B p v (Set.Ioo 0 b) (rotatePoint 0 north) (cross north) Ψ
        (fun _ => 1) (fun t => 2 * ε * t) 1 1 0 ∧
      IsAxisCircle Γ 0 north 1 ∧ MatchesRotationToAllOrders Γ (cross north) 0 north ∧
      (∀ x ∈ Γ, primitiveRank Ψ x = 0) ∧
      ∀ x ∈ Γ, ∃ w : E3, iteratedFDeriv ℝ 4 Ψ x (fun _ => w) = 24 * ε

end QS
