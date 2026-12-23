module

public import QS.Proofs.CoreZeroGainDivergence
public import QS.Proofs.CoreZeroGainHere
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Leading terms of the divergence and transverse Laplacian rows. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def lap (f : Field) := r.x (r.x f) + r.y (r.y f)

def Harm (f : Field) (j : ℕ) : Prop :=
  ∀ m, m+2 ≤ j → (r.top f j m + r.top f j (m+2)) =O[sweep] r.I j

theorem divV_top {j m} (e : m+1 ≤ j) :
    (r.top r.chi j m + r.top r.eta j (m+1)) =O[sweep] r.I j := by
  cases j with
  | zero => omega
  | succ j =>
    have l : m ≤ j := by omega
    have p := test_below r.divV_order l (show j+0 < j+1 by omega)
    have q := top_add (a := r.I (j+1)) (j := j) (m := m)
      (f := r.x r.chi) (g := r.y r.eta)
      (smAct r.frame.sN r.ordV.sm) (smAct r.frame.sL r.ordW.sm)
    rw [top_y] at q
    exact (q.trans ((top_x l (r.ordV.below (j+1))).add (Modulo.refl _))).symm.merge p

theorem divU_top {j m} (e : m+1 ≤ j) :
    (r.top r.phi j m + r.here r.c*r.top r.psi j (m+1)) =O[sweep] r.I j := by
  cases j with
  | zero => omega
  | succ j =>
    have l : m ≤ j := by omega
    have p := test_below r.divU_order l (show j+0 < j+1 by omega)
    have q := top_add (a := r.I (j+1)) (j := j) (m := m)
      (f := r.x r.phi) (g := fixed r.c*r.y r.psi)
      (smAct r.frame.sN r.ordU.sm) ((r.fixed_sm r.sC).mul (smAct r.frame.sL r.ordZ.sm))
    have b := top_mul l (f := r.y r.psi) ((r.ordZ.act r.frame.sL).below j) (r.fixed_sm r.sC)
    rw [top_y] at b
    exact (q.trans ((top_x l (r.ordU.below (j+1))).add b)).symm.merge p

variable {r} {f g : Field} {j m : ℕ}

theorem lap_top (h : r.Order 0 f) (e : m ≤ j) :
    Modulo (r.I (j+2)) (r.top (r.lap f) j m)
      (r.top f (j+2) m + r.top f (j+2) (m+2)) := by
  have a := top_add (a := r.I (j+2)) (j := j) (m := m)
    (f := r.x (r.x f)) (g := r.y (r.y f))
    ((h.act r.frame.sN).act r.frame.sN).sm ((h.act r.frame.sL).act r.frame.sL).sm
  rw [top_y,top_y] at a
  have q := top_x e (f := r.x f) ((h.act r.frame.sN).below (j+1))
  have p := top_x (m := m) (j := j+1) (by omega) (h.below (j+2))
  exact a.trans ((q.trans p).add (Modulo.refl _))

theorem harmonic_of_lap (h : r.Order 0 f) (p : r.Order 1 (r.lap f)) :
    r.Harm f j := by
  intro m e
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2,by omega⟩
  have k : m ≤ n := by omega
  exact (lap_top h k).symm.merge (test_below p k (by omega))

theorem div_harm (r : Run) (u : r.Harm r.phi j) (e : m+3 ≤ j) :
    (r.top r.psi j (m+1) + r.top r.psi j (m+3)) =O[sweep] r.I j := by
  apply cancel_cost r.force_unit
  rw [mul_add]
  apply remove_cost (u m (by omega))
  rw [add_add_add_comm]
  exact (r.divU_top (m := m) (by omega)).add (r.divU_top (m := m+2) (by omega))

theorem du_top (r : Run) (e : m ≤ j) :
    Modulo (r.I j) (r.top (r.d r.phi) j m)
      (r.here r.c*r.top r.chi j m + r.here r.A₁*r.top r.phi j m +
        r.here r.A₂*r.top r.psi j m) := by
  have p := r.ordV.mul (r.fixed_sm r.sC)
  have q := r.ordU.mul (r.fixed_sm r.sA₁)
  have t := r.ordZ.mul (r.fixed_sm r.sA₂)
  have k := r.equationU.test (a := r.I j) (r.indices j m)
  refine k.trans ((top_add (p.add q).sm t.sm).trans ?_)
  exact ((top_add p.sm q.sm).trans ((top_mul e (r.ordV.below j) (r.fixed_sm r.sC)).add
    (top_mul e (r.ordU.below j) (r.fixed_sm r.sA₁)))).add
      (top_mul e (r.ordZ.below j) (r.fixed_sm r.sA₂))

theorem du_lap (r : Run) (u : r.Harm r.phi j) (d : r.Harm (r.d r.phi) j) (e : m+2 ≤ j) :
    (r.here r.c*(r.top r.chi j m + r.top r.chi j (m+2)) +
      r.here r.A₂*(r.top r.psi j m + r.top r.psi j (m+2))) =O[sweep] r.I j := by
  have k := ((r.du_top (j := j) (m := m) (by omega)).add (r.du_top e)).symm.merge (d m e)
  have t := times (u m e) (r.here_bound r.sA₁)
  apply remove_cost t
  exact (Modulo.of_eq (by ring)).merge k

end Run

end
end QS.CoreZero.Orbit
