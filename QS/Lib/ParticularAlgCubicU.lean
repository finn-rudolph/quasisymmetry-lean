module

public import QS.Lib.ParticularAlgRows
public import QS.Lib.PressureInputRow3

/-! Changes in all three columns. B₀₃ changes the cubic part of
the displacement, j₂ also changes W on the leading displacement.
Both increments are recomputed by kernel checks against the full
input recursion. One large check per module for memory. -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureInput PressureQuartic Cert

noncomputable section

def changeBefore : TTab :=
  ⟨mulO B (fullIns 3).ki vCube,
    mulO B (mulO B (fullIns 3).k (fullIns 3).σ) vCube, zeroO⟩

def changeW (a : TTab) : TTab :=
  let w := WO 3 (fullIns 3) a
  let s := mulO 3 (cO fullP.j₂) qO
  let t := leadingO (fullIns 3)
  ⟨addO w.N (mulR 3 s (RO t.N)), addO w.L (mulR 3 s (RO t.L)), subO w.T oneO⟩

def changeP (dir : TTab → TTab) (a : TTab) :=
  let t := leadingO (fullIns 3)
  addO (dotO 3 (changeW a) (dir t)) (dotO 3 (WO 1 (fullIns 3) t) (dir a))

def beforeU := addO pu3L (changeP XuO changeBefore)
def beforeV := addO pv3L (changeP XvO changeBefore)

def u12 := coeffO 1 2 (PuOfU 1 3 (fullIns 3) (wCut 1) (ufT 2 before3))

theorem cubic_u : eqvO u12 (coeffO 1 2 beforeU) = true := by decide +kernel

end

end QS.ParticularAlg.Rows
