module

public import QS.Defs.RegularBand
public import QS.Defs.RotationJets

/-! Density of nonzero-speed levels and agreement near a circular axis.
See `statements/FormalRotation.md` and `statements/BinormalTraceRotation.md`. -/

@[expose] public section

namespace QS

/-- Every nonempty open subinterval below some inner cutoff contains
a nonzero-speed label. The interval I is open and increases outwards. -/
def DenseNonzeroSpeedNearCore (I : Set ℝ) (a : ℝ → ℝ) : Prop :=
  ∃ t₀ ∈ I, ∀ D : Set ℝ, IsBandInterval (I ∩ Set.Iio t₀) D → ∃ t ∈ D, a t ≠ 0

/-- Equality with the same oriented unit rotation throughout an open
neighborhood of the whole core. The unit vector is supplied by IsAxisCircle. -/
def MatchesRotationNearCore (U Γ : Set E3) (K : E3 → E3) (o e : E3) : Prop :=
  ∃ W : Set E3, IsOpen W ∧ Γ ⊆ W ∧ W ⊆ U ∧ Set.EqOn K (rotationField o e) W

end QS
