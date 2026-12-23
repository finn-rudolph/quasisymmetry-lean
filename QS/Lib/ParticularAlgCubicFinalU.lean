module

public import QS.Lib.ParticularAlgCubicW

/-! Project the u entry of the terminal curl at u². -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureInput PressureQuartic Cert

noncomputable section

def uAfter := addO puxL (changeP XuO changeShape)

def uEnd := coeffO 2 1 (PuOfU 2 3 (fullIns 3) (ufT 2 fullW) (ufT 3 fullShape))

theorem u_end : eqvO uEnd (coeffO 2 1 uAfter) = true := by decide +kernel

end

end QS.ParticularAlg.Rows
