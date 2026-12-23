module

public import QS.Statements.JointBoozerAtlas
public import QS.Statements.FamilyTranslation
public import QS.Statements.RotationIsTranslation
public import QS.Statements.SymmetryOfMatch
public import QS.Statements.VaryingFrontier
public import QS.Statements.FiniteOrderFrontier
public import QS.Statements.FlatFrontier
public import QS.Statements.IsodynamicContinuation

@[expose] public section

namespace QS

/-- The atlas, translation results and three local continuations imply
`IsodynamicContinuation`.
See `statements/IsodynamicContinuation_of.md`. -/
def IsodynamicContinuation_of : Prop :=
  JointBoozerAtlas ∧ FamilyTranslation ∧ RotationIsTranslation ∧ SymmetryOfMatch ∧
    VaryingFrontier ∧ FiniteOrderFrontier ∧ FlatFrontier →
      IsodynamicContinuation

end QS
