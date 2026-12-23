module

public import QS.Lib.ParticularAlgShape
public import QS.Data.RowLiftJetQ2

/-! Finite check for the unrestricted profiles. The stages are separate
modules to bound the number of large kernel reductions running at once. -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureInput Cert

noncomputable section

def term2 := terminalO 2 (fullIns 2) x2L 2

theorem check_q : finalCheck 64 64 RowLift.jet_Q2_0 3 (256 ^ 2) 1 0 term2 = true := by
  decide +kernel

end

end QS.ParticularAlg.Rows
