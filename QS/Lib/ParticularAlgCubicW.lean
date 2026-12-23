module

public import QS.Lib.ParticularAlgCubicV

/-! Free scalar and the velocity on the complete shape. -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureInput Cert

noncomputable section

theorem cubic_one :
    eqvO (mulO B (cstO 2 [(1,0)]) (subO (coeffO 2 1 beforeV) (coeffO 1 2 beforeU)))
      (coeffO 1 1 (termOf 3 beforeU beforeV 3)) = true := by decide +kernel

def fullW : TTab :=
  let a := changeW changeShape
  ⟨addO wxL.N a.N, addO wxL.L a.L, addO wxL.T a.T⟩

theorem cubic_w : eqvT (WO 3 (fullIns 3) fullShape) fullW = true := by decide +kernel

end

end QS.ParticularAlg.Rows
