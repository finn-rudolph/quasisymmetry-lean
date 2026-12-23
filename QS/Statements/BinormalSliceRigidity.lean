module

public import QS.Defs.BinormalMoments
public import QS.Defs.NormalJets
public import QS.Defs.PhysicalRankOneRows

@[expose] public section

namespace QS

/-- In gauge L with zero mixed cubic the periodic lower rows give drifting
moments and a possible travelling wave. An actual filling forces constant
curvature and torsion even for an arbitrarily flat residual minimum.
See `statements/BinormalSliceRigidity.md`. -/
def BinormalSliceRigidity : Prop :=
  (∀ (d : RankOne.Data) (L : ℝ), d.c.InL → d.c.e = 0 →
    d.RegularOn Set.univ → d.HasPeriod L → d.RiccatiOn Set.univ → d.LowerRowsOn Set.univ →
      (∃ E : ℝ, d.HasDriftingMoments E) ∧
      ((∃ l t, d.k l ≠ d.k t) → d.TravellingWave)) ∧
  (∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ ε : ℝ),
        HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
        HasPrimitiveSignature Γ K Ψ 1 ε →
          ∀ (c : DiskScale) (d : RankOne.Disk),
            RankOne.Covers U Γ B p Φ K Ψ F₀ A₀ Ψ₀ ε c d → d.HasRows →
            d.data.c.InL → d.data.c.e = 0 → d.data.ConstantOn Set.univ)

end QS
