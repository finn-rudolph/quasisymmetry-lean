module

public import QS.Proofs.CoreZeroGainNormalLap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The differentiated pressure equation before projection. The
trace in z, its exceptional coefficient, the velocity terms and
both harmonic diagonal entries remain smooth fields. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def exceptional := fixed r.c*(fixed r.SZ*r.x (r.x r.psi))
def coreRow := r.lap r.accel - r.exceptional +
    2*(fixed r.c*r.x r.velocitySum) - 6*r.stress (r.d r.phi) + 2*r.leading

def Relation := ∃ a b, r.Vanish a ∧ r.Vanish b ∧ r.Mild 1 (r.coreRow - r.diag a b)

variable {r}

theorem AxisTerms.relation (p : r.AxisTerms) : r.Relation := by
  have e := (r.cornersD.adjust).trans (p.time.sub (Adjust.refl (r.stress (r.d r.phi))))
  have k := r.secondLeft.trans (p.lapDD.add e.four)
  have v := k.symm.trans r.secondRight
  change r.Offset _ at v
  have h : r.Offset r.coreRow := by
    unfold coreRow exceptional
    convert v using 1
    ring
  obtain ⟨a,b,s,t,u⟩ := h
  exact ⟨a,b,s,t,u⟩

end Run


end
end QS.CoreZero.Orbit
