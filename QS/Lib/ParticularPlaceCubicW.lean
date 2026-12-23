module

public import QS.Lib.ParticularPlaceCubicV

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

def fullShape3 := advAtO (fullIns 3) 3 before3 (termAtO 3 1 1 fullPu3 fullPv3)

def afterShift :=
  let U := cubicChange XuO cubicShift
  let V := cubicChange XvO cubicShift
  advTOf (fullIns 3) 3 cubicShift (termOf 3 U V 3)

def fullWx :=
  let w := cubicW afterShift
  ({ N := addO wxL.N w.N, L := addO wxL.L w.L, T := addO wxL.T w.T } : TTab)

theorem fullWx_check : eqvT (WO 3 (fullIns 3) fullShape3) fullWx = true := by decide +kernel

end

end QS.PressurePlace.Rows
