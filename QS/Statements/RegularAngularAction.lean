module

public import QS.Defs.AngularAction

@[expose] public section

namespace QS

/-- The primitive angular translations give a smooth free action on the whole
regular interval, with smooth profiles and primitive, in either orientation.
See `statements/RegularAngularAction.md`. -/
def RegularAngularAction : Prop :=
  ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasAngularLeaves V B s I →
      ∃ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction V B s I Φ K Ψ A a ∧
        ∀ C : ℝ, IsRegularAngularAction V B s I (fun v => Φ (-v)) (-K)
          (fun x => C - Ψ x) (-A) (-a)

end QS
