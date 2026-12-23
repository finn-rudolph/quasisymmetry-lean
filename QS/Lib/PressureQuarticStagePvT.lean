module

public import QS.Lib.PressureQuarticTables

/-! `pvT_check` checks the term `W.T · ∂F.T` of `[u v³] Pv d F`, recomputed from the
table operations and compared with a literal table (`QS/Data/PressureQuarticDataS.lean`). Used by
`c43_identified_keys` (`PressureQuarticKeyChecks`). -/

@[expose] public section

namespace QS.PressureQuartic

open QS QS.Cert QS.PressureInput

noncomputable section

-- The evaluation recurses deeper than the default `maxRecDepth` (512): "(kernel) deep recursion detected".
set_option maxRecDepth 1000000 in
/-- The term `W.T · ∂F.T` of `[u v³] Pv d F` agrees with the literal table. -/
theorem pvT_check : eqvO (pvPiece a4L b4L 2) pvTL = true := by decide +kernel

end

end QS.PressureQuartic
