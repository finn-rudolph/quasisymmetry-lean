module

public import QS.Defs.BinormalMoments
public import QS.Defs.RankOneExamples

@[expose] public section

namespace QS

/-- A physical radial disk and a separate local moving wave before imposing
periodicity or a strict transverse minimum.
See `statements/BinormalSliceRigidity.md`. -/
def BinormalSliceRigidity_witness : Prop :=
  (∀ p₀ : ℝ, ∃ d, FillingExample.RadialControl p₀ d ∧ d.data.LowerRowsOn Set.univ ∧
    ∀ l : ℝ, 2 * d.data.y l / d.data.K l = -1 ∧ 0 < Moments.r d.data.L₀ d.data.y l) ∧
  (∃ (d : RankOne.Data) (J : Set ℝ), 0 ∈ J ∧ IsPreconnected J ∧
    d.c.InL ∧ d.c.e = 0 ∧ d.c.d₃ = 0 ∧ d.c.a₃ = 0 ∧
    (∀ i j : ℕ, 4 ≤ i + j → i + j ≤ 5 → d.c.higher i j = 0) ∧
    d.c.I = 0 ∧ d.c.P = -9 ∧ d.k 0 = 1 ∧ d.L₀ 0 = 1 ∧ d.s 0 = 0 ∧
    d.RegularOn J ∧ d.RiccatiOn J ∧ d.LowerRowsOn J ∧
    ∀ l ∈ J, 0 < deriv d.k l ∧ d.y l = 1 / (2 * d.K l) ∧
      deriv d.L₀ l = d.y l / d.K l - d.K l / 4 ∧ deriv d.y l = -d.L₀ l / d.K l)

end QS
