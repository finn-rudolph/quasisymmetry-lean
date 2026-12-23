module

public import QS.Lib.ParticularPlaceCJac
public import QS.Lib.PressureQuarticTrunc
public import QS.Lib.PressureInputRow3X3

/-! Project before comparing the two entries needed in the v² column.
The formulas describe the change relative to the cubic tables in `PressureInputRow3`.
All checks use the original unrestricted input. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput PressureQuartic Cert

noncomputable section

def wCut (a : ℕ) := ufT a (WOf 3 (fullIns 3) (ufT a before3) (ufT (a + 1) before3))

def puCut := coeffO 0 3 (PuOfU 0 3 (fullIns 3) (wCut 0) (ufT 1 before3))

def kSq := mulP (var 0) (var 0)
def kiSq := mulP (var 1) (var 1)
def tiltSq := mulP kSq (mulP pilotSigma pilotSigma)
def shared := addP (mulP (addP (negP kiSq) tiltSq) (var 5))
    (shiftP 2 0 (mulP (mulP (var 3) (var 4)) (var 12)))

def puEntry : OTab := addO (coeffO 0 3 pu3L) (cO
    (addP (mulP (addP shared (mulP kSq (var 4))) (fullP.b 0 3))
      (negP (mulP (addP kiSq tiltSq) fullP.j₂))))

theorem check_pu : eqvO puCut puEntry = true := by decide +kernel

end

end QS.PressurePlace.Rows
