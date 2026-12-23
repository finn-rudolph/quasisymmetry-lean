module

public import QS.Lib.PressureQuarticTables

/-! `pvL_check` checks the term `W.L · ∂F.L` of `[u v³] Pv d F`, with `W.L` the checked `wvLL`,
recomputed from the table operations and compared with a literal table
(`QS/Data/PressureQuarticDataS.lean`). Used by `c43_identified_keys`
(`PressureQuarticKeyChecks`, where `wvLL` is checked by `wL_check`). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluation recurses deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
/-- The term `W.L · ∂F.L` of `[u v³] Pv d F`, with `W.L` the checked `wvLL` agrees with the literal table. -/
theorem pvL_check : eqvO (pvPieceW wvLL a4L b4L 1) pvLL = true := by decide +kernel

end

end QS.PressureQuartic
