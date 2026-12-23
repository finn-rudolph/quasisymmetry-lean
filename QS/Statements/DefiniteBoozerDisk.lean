module

public import QS.Defs.DiskScaling
public import QS.Defs.NormalJets

@[expose] public section

namespace QS

/-- A definite Hessian of the action primitive gives a normalized flux disk
covering the same small tori.
See `statements/DefiniteBoozerDisk.md`. -/
def DefiniteBoozerDisk : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ ε : ℝ),
        HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
        HasPrimitiveSignature Γ K Ψ 2 ε →
          ∃ (c : DiskScale) (d : BoozerDisk),
            IsBoozerDisk (c.dilate '' U) (c.field B) (c.pressure p) d ∧
            CoversCore U Γ s I Φ K Ψ F₀ A₀ ε c d

end QS
