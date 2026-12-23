module

public import QS.Proofs.RankMixedFourSliceJets
import QS.Proofs.RankMixedLowSlice

namespace QS.RankSlice

/-- The three jet identities of `BinormalSliceRigidity`. The polynomials live in
`RankMixedFourSliceJets` so the proof by evaluation can use them without an import cycle. -/
public theorem row_jets (d : RankOne.Data) (hL : d.c.InL) (he : d.c.e = 0) (hd : d.c.d₃ = 0)
    (reg : d.RegularOn Set.univ) (ric : d.RiccatiOn Set.univ) (l : ℝ) :
    d.K l * d.row 2 0 l = n20 (realJets d l) ∧
      3 * d.K l * d.row 3 1 l = n31 (realJets d l) ∧
      6 * d.K l * d.row 3 2 l = n32 (realJets d l) :=
  QS.RankMixed.row_jets_proof d hL he hd reg ric l

end QS.RankSlice
