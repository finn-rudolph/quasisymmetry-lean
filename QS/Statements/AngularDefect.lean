module

public import QS.Defs.ActionAverage

@[expose] public section

namespace QS

/-- The current defect is transported by the field and has a smooth potential
given by a weighted orbit integral. A free extension of the action gives the
spatial identities on the whole solid.
See `statements/AngularDefect.md`. -/
def AngularDefect : Prop :=
  (∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasAngularLeaves V B s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction V B s I Φ K Ψ A a → HasRegularDefect V B p s Φ K Ψ a) ∧
  (∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsExtendedAngularAction U Γ B s I Φ K Ψ A a →
          HasAngularIdentities U B p Φ K Ψ ∧
          ∀ x ∈ Γ, currentDefect B Φ x = 0 ∧ defectPotential B Φ x = 0)

end QS
