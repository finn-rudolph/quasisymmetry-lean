module

public import QS.Proofs.CoreZeroGainStrong
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The zero-order fields in the two divergence conditions remain
controlled after two magnetic derivatives. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {X : VF}

theorem mildDU : r.Mild 0 (r.d r.phi) :=
  (((r.mildV.mul (r.fixed_sm r.sC)).add (r.mildU.mul (r.fixed_sm r.sA₁))).add
    (r.mildZ.mul (r.fixed_sm r.sA₂))).eq (smAct r.frame.sB r.ordU.sm)
      (fun z hz => (r.equationU z hz).symm)

theorem mildDZ : r.Mild 0 (r.d r.psi) :=
  ((r.mildW.add (r.mildU.mul (r.fixed_sm r.sB₁))).add
    (r.mildZ.mul (r.fixed_sm r.sB₂))).eq (smAct r.frame.sB r.ordZ.sm)
      (fun z hz => (r.equationZ z hz).symm)

theorem basicU : r.Basic r.phi := ⟨r.mildU.strong,r.mildDU.strong.first⟩

theorem basicZ : r.Basic r.psi := ⟨r.mildZ.strong,r.mildDZ.strong.first⟩

theorem basicT : r.Basic r.tang :=
  (r.basicU.mul (r.fixed_sm r.sP₁)).add (r.basicZ.mul (r.fixed_sm r.sP₂))

theorem mildRow (s : r.frame.Smooth X) : r.Mild 0 (r.row X) :=
  ((r.basicT.toMild.mul (r.fixed_sm (r.sFlow r.frame.sT s))).add
    (r.mildV.mul (r.fixed_sm (r.sFlow r.frame.sN s)))).add
      (r.mildW.mul (r.fixed_sm (r.sFlow r.frame.sL s)))

theorem dv_eq (s : r.frame.Smooth X) :
    r.same (r.d (r.dotV X)) (r.row X-act X r.phi) := by
  intro z hz x hx
  exact eq_sub_of_add_eq (r.equationV s z hz hx)

theorem strongDV (s : r.frame.Smooth X) : r.Strong 1 (r.d (r.dotV X)) :=
  ((r.mildRow s).strong.asOne.sub (r.mildU.transport r.mildDU s)).eq
    (smAct r.frame.sB (r.smSecond.inner ℝ (r.fixed_sm s))) fun _ hz =>
      (r.dv_eq s _ hz).symm

theorem basicV : r.Basic r.chi := ⟨r.mildV.strong,(r.strongDV r.frame.sN).first⟩
theorem basicW : r.Basic r.eta := ⟨r.mildW.strong,(r.strongDV r.frame.sL).first⟩

theorem basicRow (s : r.frame.Smooth X) : r.Basic (r.row X) :=
  ((r.basicT.mul (r.fixed_sm (r.sFlow r.frame.sT s))).add
    (r.basicV.mul (r.fixed_sm (r.sFlow r.frame.sN s)))).add
      (r.basicW.mul (r.fixed_sm (r.sFlow r.frame.sL s)))

theorem basicDU : r.Basic (r.d r.phi) :=
  (((r.basicV.mul (r.fixed_sm r.sC)).add (r.basicU.mul (r.fixed_sm r.sA₁))).add
    (r.basicZ.mul (r.fixed_sm r.sA₂))).eq (smAct r.frame.sB r.ordU.sm)
      (fun z hz => (r.equationU z hz).symm)

theorem basicDZ : r.Basic (r.d r.psi) :=
  ((r.basicW.add (r.basicU.mul (r.fixed_sm r.sB₁))).add
    (r.basicZ.mul (r.fixed_sm r.sB₂))).eq (smAct r.frame.sB r.ordZ.sm)
      (fun z hz => (r.equationZ z hz).symm)

variable {r} {f g : Field}

theorem Basic.dmul (h : r.Basic f) (k : r.Basic (r.d f)) (p : r.Sm g) :
    r.Basic (r.d (g*f)) :=
  ((k.mul p).add (h.mul (smAct r.frame.sB p))).eq
    (smAct r.frame.sB (f := g*f) (p.mul h.sm)) fun _ hz => (r.act_mul _ p h.sm _ hz).symm

theorem Basic.dadd (h : r.Basic f) (k : r.Basic g) (p : r.Basic (r.d f))
    (q : r.Basic (r.d g)) : r.Basic (r.d (f+g)) :=
  (p.add q).eq (smAct r.frame.sB (f := f+g) (h.sm.add k.sm))
    fun _ hz => (r.act_add _ h.sm k.sm _ hz).symm

variable (r)

theorem basicDT : r.Basic (r.d r.tang) :=
  Basic.dadd (r.basicU.mul (r.fixed_sm r.sP₁)) (r.basicZ.mul (r.fixed_sm r.sP₂))
    (r.basicU.dmul r.basicDU (r.fixed_sm r.sP₁)) (r.basicZ.dmul r.basicDZ (r.fixed_sm r.sP₂))

end Run


end
end QS.CoreZero.Orbit
