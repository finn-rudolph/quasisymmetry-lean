module

public import QS.Proofs.CoreZeroGainCommuteK
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Split the differentiated traces into magnetic and drift terms.
The leading drift occurs only in the second trace. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f : Field} {j m : ℕ}

def rowAt (r : Run) (f : Field) (j m : ℕ) := r.val (act r.b.K (word (r.indices j m) f))
def trace (r : Run) (f : Field) (j) := r.top f j 0+r.top f j 2

theorem split_slot (h : r.Order 0 f) (d : r.Below (r.damp j) j (r.d f)) (e : m ≤ j) :
    Modulo (r.damp j) (r.rowAt f j m)
      (r.Q*r.top (r.d f) j m+r.here r.h*r.top f (j+1) (m+1)) := by
  have k := (through h e).trans ((r.split f).test _)
  have a := (h.act r.frame.sB).mul (r.fixed_sm r.sQ)
  have b := (h.act r.frame.sN).mul (r.fixed_sm r.sg)
  have c := (h.act r.frame.sL).mul (r.fixed_sm r.sh)
  have p := k.trans ((top_add (a.add b).sm c.sm).trans ((top_add a.sm b.sm).add (Modulo.refl _)))
  have q : Modulo (r.damp j) (r.top (fixed r.q*r.d f) j m) (r.Q*r.top (r.d f) j m) := by
    rw [← r.q_period]
    exact top_mul e d (r.fixed_sm r.sQ)
  have l : (r.indices j m).length + (0+1) = j+1 := by rw [r.index_length e]
  have t := drift_mul (h.act r.frame.sN) r.sg (fun _ s => r.dg_small s)
    (r.indices_work _ _) l
  have u := drift_mul (h.act r.frame.sL) r.sh (fun _ s => r.dh_small s)
    (r.indices_work _ _) l
  have z : Modulo (r.damp j) (r.top (fixed r.g*r.x f) j m) 0 := by
    refine t.trans (Modulo.of_event ?_)
    filter_upwards [r.g_zero] with x hx
    simp [hx]
  rw [← top_y]
  exact (p.trans ((q.add z).add u)).eq (by rw [add_zero]; rfl)

theorem split_trace (h : r.Order 0 f) (d : r.Below (r.damp j) j (r.d f)) (e : 2 ≤ j) :
    Modulo (r.damp j) (r.rate f j)
      (r.Q*r.trace (r.d f) j+r.here r.h*(r.top f (j+1) 1+r.top f (j+1) 3)) :=
  ((split_slot h d (Nat.zero_le _)).add (split_slot h d e)).eq (by
    unfold trace
    simp only [Nat.reduceAdd]
    ring)

theorem Complete.belowW (p : r.Complete j) :
    r.Below (r.damp j) j (r.d r.eta) := by
  refine ⟨smAct r.frame.sB r.ordW.sm,fun n l => ?_⟩
  have d := (r.ordDW n).scale (((r.monoJ (show n ≤ j-1 by omega)).trans
    (left (r.pJ _) r.pM)).trans (r.I_damp j))
  have h := d.sub ((p.jetU.trim (show n+1 ≤ j from l)).act (show r.frame.Smooth r.L from r.frame.sL))
  rwa [add_sub_cancel_right] at h

theorem driftZ (u : r.Harm r.phi (j+1)) (e : 2 ≤ j) :
    (r.top r.psi (j+1) 1+r.top r.psi (j+1) 3) =O[sweep] r.I (j+1) :=
  r.div_harm u (by omega : 0+3 ≤ j+1)

theorem driftW (d : r.Harmonic (j+1)) (e : 2 ≤ j) :
    Modulo (r.I (j+1)) (r.here r.c*(r.top r.eta (j+1) 1 + r.top r.eta (j+1) 3))
      (r.here r.A₂*r.Z (j+1)) := by
  have a := r.divV_top (j := j+1) (by omega : 0+1 ≤ j+1)
  have b := r.divV_top (j := j+1) (by omega : 2+1 ≤ j+1)
  have h := times (over_sum a b) r.force_unit.1
  have k := d.stream (by omega)
  have t := over_sum h k.neg_left
  unfold Modulo
  exact (Modulo.of_eq (by funext x; simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]; ring)).merge t

end Run

end
end QS.CoreZero.Orbit
