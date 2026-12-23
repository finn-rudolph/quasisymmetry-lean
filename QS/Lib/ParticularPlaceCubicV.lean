module

public import QS.Lib.ParticularPlaceCubicU

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

theorem fullPv3_check : eqvO (PvAtOf 2 1 (fullIns 3) (WO 3 (fullIns 3) before3) before3) fullPv3 = true := by decide +kernel

end

end QS.PressurePlace.Rows
