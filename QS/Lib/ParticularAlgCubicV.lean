module

public import QS.Lib.ParticularAlgCubicU

/-! The corresponding v derivative and the free pivot. -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureInput PressureQuartic Cert

noncomputable section

def v21 := coeffO 2 1 (PvOfU 2 3 (fullIns 3) (wCut 2) (ufT 2 before3))

theorem cubic_v : eqvO v21 (coeffO 2 1 beforeV) = true := by decide +kernel

def fullShape := advTOf (fullIns 3) 3 before3 (termOf 3 beforeU beforeV 3)

def changeShape := advTOf (fullIns 3) 3 changeBefore
  (termOf 3 (changeP XuO changeBefore) (changeP XvO changeBefore) 3)

end

end QS.ParticularAlg.Rows
