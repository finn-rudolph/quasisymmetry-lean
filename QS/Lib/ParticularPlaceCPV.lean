module

public import QS.Lib.ParticularPlaceCPU

/-! The second projected entry for C₃₂. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput PressureQuartic Cert

noncomputable section

def pvCut := coeffO 1 2 (PvOfU 1 3 (fullIns 3) (wCut 1) (ufT 1 before3))

def pvEntry : OTab := addO (coeffO 1 2 pv3L) (cO
    (addP (shiftP 3 0 (mulP (addP shared (negP (mulP kSq (var 4)))) (fullP.b 0 3)))
      (mulP kSq fullP.j₂)))

theorem check_pv : eqvO pvCut pvEntry = true := by decide +kernel

end

end QS.PressurePlace.Rows
