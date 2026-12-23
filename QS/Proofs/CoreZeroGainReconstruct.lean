module

public import QS.Proofs.CoreZeroGainTransverse
public import QS.Proofs.CoreZeroGainLift
public import QS.Proofs.CoreZeroGainResolve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The real traces account for the two slots not fixed by the
harmonic pair. This argument applies starting at degree five. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f : Field} {j m : ℕ} {a : Sig}

structure Harmonic (r : Run) (j : ℕ) : Prop where
  pressure : r.Harm r.phi j
  magnetic : r.Harm (r.d r.phi) j

namespace Harmonic

theorem velocity (h : r.Harmonic j) (l : 1 ≤ m) (e : m+2 ≤ j) :
    (r.top r.chi j m + r.top r.chi j (m+2)) =O[sweep] r.I j := by
  obtain _|m := m
  · omega
  have k := r.du_lap h.pressure h.magnetic e
  have t := times (r.div_harm h.pressure e) (r.here_bound r.sA₂)
  apply cancel_cost r.force_unit
  rw [add_comm] at k
  exact remove_cost t k

theorem cycle (h : r.Harmonic j) : Cycle (r.I j) (r.top r.chi j) j :=
  fun _ l e => h.velocity (by omega) e

theorem stream (h : r.Harmonic j) (e : 2 ≤ j) :
    (r.here r.c*(r.top r.chi j 0+r.top r.chi j 2) +
      r.here r.A₂*r.Z j) =O[sweep] r.I j := by
  rw [r.traceZ]
  exact r.du_lap h.pressure h.magnetic e

end Harmonic

theorem recover_pair (v : ℕ → Sig) (g : weight (v 2) (v 3) =O[sweep] a)
    (c : ∀ m, 1 ≤ m → m+2 ≤ j → (v m+v (m+2)) =O[sweep] a)
    (e : 3 ≤ j) (l : 1 ≤ m) (p : m ≤ j) : v m =O[sweep] a := by
  have h := (fstW _ _).trans g
  have k := (sndW _ _).trans g
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => omega
    | 1 =>
      have q := c 1 le_rfl e
      rw [add_comm] at q
      exact remove_cost k q
    | 2 => exact h
    | m+3 =>
      exact remove_cost (ih (m+1) (by omega) (by omega) (by omega))
        (c (m+1) (by omega) p)

theorem from_trace (v : ℕ → Sig)
    (h : (v 0+v 2) =O[sweep] a) (k : ∀ m, 1 ≤ m → m ≤ j → v m =O[sweep] a)
    (e : 2 ≤ j) (p : m ≤ j) : v m =O[sweep] a := by
  cases m with
  | zero => rw [add_comm] at h; exact remove_cost (k 2 (by decide) e) h
  | succ _ => exact k _ (by omega) p

structure Complete (r : Run) (j : ℕ) : Prop where
  high : 5 ≤ j
  h : r.Harmonic j
  response : r.Response j

namespace Complete

theorem pressure (p : r.Complete j) (e : m ≤ j) : r.top r.phi j m =O[sweep] r.budgetJ j :=
  from_trace (r.top r.phi j) ((p.h.pressure 0 (by have := p.high; omega)).trans (r.I_budget _))
    (fun _ l u => recover_pair _ (r.U_budget (by have := p.high; omega) p.h.cycle p.response)
      (fun i _ t => (p.h.pressure i t).trans (r.I_budget _)) (by have := p.high; omega) l u)
    (by have := p.high; omega) e

theorem binormal (p : r.Complete j) (e : m ≤ j) : r.top r.psi j m =O[sweep] r.budgetJ j := by
  have t := (r.Z_R j).trans (r.R_budget j)
  rw [r.traceZ] at t
  refine from_trace _ t ?_ (by have := p.high; omega) e
  rintro (_|n) l u
  · omega
  exact cancel_cost r.force_unit (remove_cost (p.pressure (by omega : n ≤ j))
    ((r.divU_top u).trans (r.I_budget j)))

theorem correction (p : r.Complete j) :
    (r.top r.chi j 0+r.top r.chi j 2) =O[sweep] r.budgetJ j := by
  have d := (p.h.stream (by have := p.high; omega)).trans (r.I_budget j)
  rw [add_comm] at d
  exact cancel_cost r.force_unit (remove_cost
    (times ((r.Z_R j).trans (r.R_budget j)) (r.here_bound r.sA₂)) d)

theorem normal (p : r.Complete j) (e : m ≤ j) : r.top r.chi j m =O[sweep] r.budgetJ j :=
  from_trace _ p.correction
    (fun _ l u => recover_pair _ (r.V_budget p.h.cycle)
      (fun _ i t => (p.h.velocity i t).trans (r.I_budget _)) (by have := p.high; omega) l u)
    (by have := p.high; omega) e

theorem last (p : r.Complete j) (e : m ≤ j) : r.top r.eta j m =O[sweep] r.budgetJ j := by
  have t := (r.raw_R j).trans (r.R_budget j)
  refine from_trace (r.top r.eta j) t ?_ (by have := p.high; omega) e
  rintro (_|n) l u
  · omega
  exact remove_cost (p.normal (by omega : n ≤ j)) ((r.divV_top u).trans (r.I_budget j))

theorem full (p : r.Complete j) : r.J j =O[sweep] r.budgetJ j := by
  have u := r.ordU.ambient (r.I_budget j) (fun _ e => p.pressure e) r.ordDU
  have z := r.ordZ.ambient (r.I_budget j) (fun _ e => p.binormal e) r.ordDZ
  have v := r.ordV.ambient₂ (r.I_budget j) (fun _ e => p.normal e) r.frame.sN r.ordDV u
  have w := r.ordW.ambient₂ (r.I_budget j) (fun _ e => p.last e) r.frame.sL r.ordDW u
  exact u.assemble z v w

end Complete
end Run

end
end QS.CoreZero.Orbit
