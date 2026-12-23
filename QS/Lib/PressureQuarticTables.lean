module

public import QS.Lib.PressureQuarticSplit
public import QS.Data.PressureQuarticDataA
public import QS.Data.PressureQuarticDataB
public import QS.Data.PressureQuarticDataWv
public import QS.Data.PressureQuarticDataS
public import QS.Data.PressureQuarticDataE

/-! **Degree-four tables for the two entries of C₄₃.**

`gen/pressure_quartic_tables.py --emit` writes `QS/Data/PressureQuarticData*.lean`. For
`F = beforeFree d 4 (shape d 3)`, `PressureQuarticKeyChecks` checks the longitudinal
correction `a4L` modulo `u⁴`, the Jacobian correction `b4L` modulo `u³` and the components
`wvNL`, `wvLL` of `W d F` modulo `u²`. `PressureQuarticStagePu*` and `PressureQuarticStagePv*`
check the dot product terms N, L, T and the density term D. In `PressureQuarticFinal`, the two
sums give `pu04L = [v⁴] Pu d F` and `pv13L = [u v³] Pv d F` for `c43_final`.
`PlaceProjectionTables` reuses all these tables for the unrestricted row. -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput QS.PressureQuartic.Data

noncomputable section

def a4L : OTab := some (a4_N, a4_T)

def b4L : OTab := some (b4_N, b4_T)

def pu04L : OTab := some (pu04_N, pu04_T)

def pv13L : OTab := some (pv13_N, pv13_T)

def puNL : OTab := some (puN_N, puN_T)

def puLL : OTab := some (puL_N, puL_T)

def puTL : OTab := some (puT_N, puT_T)

def puDL : OTab := some (puD_N, puD_T)

def pvNL : OTab := some (pvN_N, pvN_T)

def pvLL : OTab := some (pvL_N, pvL_T)

def pvTL : OTab := some (pvT_N, pvT_T)

def pvDL : OTab := some (pvD_N, pvD_T)

def wvNL : OTab := some (wvN_N, wvN_T)

def wvLL : OTab := some (wvL_N, wvL_T)

end

end QS.PressureQuartic
