module

public import QS.Proofs.CoreZeroGainEquationRate
public import QS.Proofs.CoreZeroGainPeak
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Seventh pressure identity. The two consecutive projections
work from degree four and have a common nonzero real coefficient. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {n m : ℕ}

def forcePair := half*r.here r.pivot

theorem forcePairUnit : r.forcePair =Θ[sweep] (1:Sig) := by
  have e : half =Θ[sweep] (1:Sig) := by
    refine ⟨half_bound,?_⟩
    simpa only [half_add] using over_sum (isBigO_refl half sweep) (isBigO_refl half sweep)
  have k : (half*r.here r.pivot) =Θ[sweep] ((1:Sig)*1) := e.mul r.pivotUnit
  rwa [one_mul] at k

theorem seventhMod (h : 2 ≤ n) (l : m ≤ n) :
    Modulo (r.rowCost (n+2)) (r.top r.seventhRow n m)
      (4*(r.C*r.stressTop (n+3) m) + 2*(r.here r.pivot*(r.C*r.v' (n+2) m))) := by
  have k := (r.ordStress r.ordU).act r.frame.sN
  have i := (k.mul (r.fixed_sm r.sC)).mul r.four_smooth
  have v := (((Column.xx r.ordV l).mul r.sC).mul r.sPivot).two
  have e := r.peak h l
  have t := top_mul l ((e.below.next r.frame.sN).mul (r.fixed_sm r.sC)) r.four_smooth
  exact (top_add i.sm v.ord.sm).trans ((t.trans ((e.plus l r.sC).mul four_bound)).add
    (v.value.scale (r.I_row _)))

theorem fromWeak (p : r.Weak 2 r.seventhRow) (h : 2 ≤ n) (l : m ≤ n) :
    Soft (r.stressTop (n+3) m + r.forcePair*r.v' (n+2) m)
      (r.rowCost (n+2)) (r.J (n+2)) := by
  have v := (p.top h l).sub (Soft.of_O (r.seventhMod h l))
  rw [sub_sub_cancel] at v
  apply v.pre
  apply cancel_cost r.force_unit
  have k := times (isBigO_refl (4*(r.C*r.stressTop (n+3) m)+
    2*(r.here r.pivot*(r.C*r.v' (n+2) m))) sweep) (times half_bound half_bound)
  convert k using 1
  funext x
  simp only [C,forcePair,half,Pi.mul_apply,Pi.add_apply,Pi.ofNat_apply]
  ring

variable {r}

theorem Relation.seventh (p : r.Relation) (j) (h : 4 ≤ j) : r.Seventh j := by
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2,by omega⟩
  refine ⟨r.forcePair,r.forcePairUnit,fun m e => ?_⟩
  have a := (r.fromWeak (r.weakSeventh p) (by omega : 2 ≤ n) (by omega : m ≤ n)).sub
    (r.traceError (n := n) (m := m) (by omega))
  convert a using 1
  ring

end Run


end
end QS.CoreZero.Orbit
