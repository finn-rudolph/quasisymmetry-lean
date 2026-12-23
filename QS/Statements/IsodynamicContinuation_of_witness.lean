module

public import QS.Statements.IsodynamicContinuation_of
public import QS.Statements.IsodynamicContinuation_witness

@[expose] public section

namespace QS

/-- The seven premises together with a closed-line example of the initial symmetry.
See `statements/IsodynamicContinuation_of.md`. -/
def IsodynamicContinuation_of_witness : Prop :=
  (JointBoozerAtlas ∧ FamilyTranslation ∧ RotationIsTranslation ∧ SymmetryOfMatch ∧
    VaryingFrontier ∧ FiniteOrderFrontier ∧ FlatFrontier) ∧
  IsodynamicContinuation_witness

end QS
