module

public import QS.Statements.FlatFrontier_witness
import QS.Proofs.FlatFrontierEstimates_witness

namespace QS

public theorem FlatFrontier_witness.below :
    ∃ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
      (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3),
      FrontierSetting V B p s I X M N Φ Z o e 0 ∧
      MatchesRotationOn V s (I ∩ Set.Iio 0) Z o e ∧
      (∀ x ∈ V, strengthSq B x = 1 ∧ angularPairing B Z x ≠ 0) ∧
      ∀ n, HasFluxStrengthJet B X 0 n := by
  obtain ⟨d, hd, zero, _, _, unit, jet, _⟩ := FlatFrontierEstimates_witness.proof
  have h := hd.frontier
  have below := hd.below
  rw [zero] at h below jet
  exact ⟨d.V, d.B, d.p, d.s, d.I, d.X, d.M, d.N, d.Φ, d.Z, d.o, d.e, h, below, unit, jet⟩

public theorem FlatFrontier_witness.proof : FlatFrontier_witness := by
  obtain ⟨V, B, p, s, I, X, M, N, Φ, Z, o, e, h, _, rest⟩ := FlatFrontier_witness.below
  exact ⟨V, B, p, s, I, X, M, N, Φ, Z, o, e, h, rest⟩

end QS
