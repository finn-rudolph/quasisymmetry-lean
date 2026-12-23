module

public import QS.Lib.PressureQuarticTables

/-! **The final comparison of `C₄₃`.** The literal entries `[v⁴] Pu d F` (`pu04L`) and
`[u v³] Pv d F` (`pv13L`), `F = beforeFree d 4 (shape d 3)`, give
`jet_C43_0 = 72 ([u v³] Pv d F - 4 [v⁴] Pu d F)` after the Laurent substitution of the guards
(`finalCheck`). Each entry is the sum of its four checked pieces (`puSum_check`,
`pvSum_check`; the pieces in `PressureQuarticStagePu{N,L,T,D}`, `…StagePv{N,L,T,D}`). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

/-- `jet_C43_0 = 72 · (pv13 - 4 pu04)` modulo the guards. -/
theorem c43_final : finalCheck 64 64 QS.RowLift.jet_C43_0 72 0 0 0 (c43O pu04L pv13L) = true := by
  decide +kernel

/-- `pu04 = puN + puL + puT - puD` up to scales and the guards. -/
theorem puSum_check : eqvO (pieceSum puNL puLL puTL puDL) pu04L = true := by decide +kernel

/-- `pv13 = pvN + pvL + pvT - pvD` up to scales and the guards. -/
theorem pvSum_check : eqvO (pieceSum pvNL pvLL pvTL pvDL) pv13L = true := by decide +kernel

end

end QS.PressureQuartic
