module

public import QS.Defs.RankExamples

@[expose] public section

namespace QS

open FillingExample

/-- All three ranks and both directions of the rank-one kernel occur.
See `statements/PrimitiveRanks.md`. -/
def PrimitiveRanks_witness : Prop :=
  ∀ p₀ : ℝ,
    IsAngularFilling U Γ resonant (fun _ => p₀) s I ∧
    HasCoreData U Γ resonant (fun _ => p₀) s I
      (rotatePoint 0 north) (cross north) (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 1 0 ∧
    (∀ x ∈ Γ, primitiveRank (fun _ => 0) x = 0) ∧
    IsAngularFilling U Γ varying (pressure p₀) s I ∧
    HasCoreData U Γ varying (pressure p₀) s I
      (rotatePoint 0 north) (cross north) (-s) (fun _ => 1) (fun _ => -1) 1 1 0 ∧
    (∀ x ∈ Γ, primitiveRank (-s) x = 2) ∧
    HasRankOneFilling verticalPrimitive (fun _ => north) p₀ ∧
    HasRankOneFilling radialPrimitive id p₀

end QS
