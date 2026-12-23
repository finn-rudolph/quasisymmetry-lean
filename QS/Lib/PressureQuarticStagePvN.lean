module

public import QS.Lib.PressureQuarticTables

/-! `pvN_check` checks the term `W.N · ∂F.N` of `[u v³] Pv d F`, with `W.N` the checked `wvNL`,
recomputed from the table operations and compared with a literal table
(`QS/Data/PressureQuarticDataS.lean`). Used by `c43_identified_keys`
(`PressureQuarticKeyChecks`, where `wvNL` is checked by `wN_check`). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluation recurses deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
/-- The term `W.N · ∂F.N` of `[u v³] Pv d F`, with `W.N` the checked `wvNL` agrees with the literal table. -/
theorem pvN_check : eqvO (pvPieceW wvNL a4L b4L 0) pvNL = true := by decide +kernel

end

end QS.PressureQuartic
