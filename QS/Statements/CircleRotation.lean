module

public import QS.Defs.CoreAction
public import QS.Defs.RotationMatch

@[expose] public section

namespace QS

/-- Given a circular core, one oriented rotation of unit angular speed has
generator K on the core and all levels below some cutoff, forming an open tube.
See `statements/CircleRotation.md`. -/
def CircleRotation : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ : ℝ),
        HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
          ∀ (o e : E3) (r : ℝ), IsAxisCircle Γ o e r →
            ∃ n : E3, (n = e ∨ n = -e) ∧ ∃ t₀ ∈ I,
              let D := I ∩ Set.Iio t₀
              IsBandInterval I D ∧ IsOpen (Γ ∪ {x | x ∈ U \ Γ ∧ s x < t₀}) ∧
              Set.EqOn K (rotationField o n) Γ ∧ MatchesRotationOn (U \ Γ) s D K o n

end QS
