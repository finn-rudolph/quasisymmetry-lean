module

public import QS.Proofs.CoreZeroGainCoreFrame
public import QS.Proofs.CoreZeroGainSeventh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Close the three differentiated pressure equations on an arbitrary
departing sequence, with the fit at its original phase zero. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

theorem pressure (r : Run) : r.Pressure := by
  have e := r.axisTerms.relation
  exact r.equations (fun j _ _ => r.fifth j)
    (fun j l _ => e.sixth j l) (fun j l _ => e.seventh j l)

end Run


end
end QS.CoreZero.Orbit
