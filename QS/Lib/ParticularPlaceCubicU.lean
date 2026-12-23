module

public import QS.Lib.ParticularPlaceCRows
public import QS.Lib.PressureInputRow3
public import QS.Lib.PressureFastKey

/-! Full degree three. The difference from the calculation under `PilotRegime`
is supported in degree three itself. Compute the change in W and in
each column from the first and third homogeneous parts, then check the
whole unrestricted column against the recurrence. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

def cubicShift : TTab := ⟨mulO B (fullIns 3).ki vCube,
  mulO B (mulO B (fullIns 3).k (fullIns 3).σ) vCube, zeroO⟩

def cubicW (E : TTab) : TTab :=
  let w := WO 3 (fullIns 3) E
  let L := leadingO (fullIns 3)
  let J := mulO 3 (cO fullP.j₂) qO
  ⟨addO w.N (mulR 3 J (RO L.N)), addO w.L (mulR 3 J (RO L.L)), subO w.T oneO⟩

def cubicChange (f : TTab → TTab) (E : TTab) : OTab :=
  let L := leadingO (fullIns 3)
  addO (dotO 3 (cubicW E) (f L)) (dotO 3 (WO 1 (pilotIns 3) L) (f E))

def fullPu3 := addO (coeffO 1 2 pu3L) (coeffO 1 2 (cubicChange XuO cubicShift))
def fullPv3 := addO (coeffO 2 1 pv3L) (coeffO 2 1 (cubicChange XvO cubicShift))

theorem fullPu3_check :
    eqvO (PuAtOf 1 2 (fullIns 3) (WO 3 (fullIns 3) before3) before3) fullPu3 = true := by
  decide +kernel

end

end QS.PressurePlace.Rows
