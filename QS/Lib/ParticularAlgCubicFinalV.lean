module

public import QS.Lib.ParticularAlgCubicFinalU

/-! Project the v entry of the terminal curl at u². -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureInput PressureQuartic Cert

noncomputable section

def vAfter := addO pvxL (changeP XvO changeShape)

def vEnd := coeffO 3 0 (PvOfU 3 3 (fullIns 3) (ufT 3 fullW) (ufT 3 fullShape))

theorem v_end : eqvO vEnd (coeffO 3 0 vAfter) = true := by decide +kernel

end

end QS.ParticularAlg.Rows
