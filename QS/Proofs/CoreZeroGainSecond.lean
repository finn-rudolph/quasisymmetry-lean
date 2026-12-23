module

public import QS.Proofs.CoreZeroGainFirst
public import QS.Proofs.CoreZeroGainSharpen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Transport of the second real trace with a uniform lower-row
constant and an arbitrary tolerance on the two top-order terms. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {j m : ℕ}

theorem wm (e : m ≤ j) :
    (r.top (r.d r.eta) j m+r.top r.phi (j+1) (m+1)) =O[sweep] r.damp j := by
  have k := (r.equationV r.frame.sL).test (a := r.damp j) (r.indices j m)
  have b : r.Jet (r.damp j) (r.indices j m).length (r.row r.frame.L) := by
    rw [r.index_length e]
    exact r.jetL _
  have p := k.merge (b.test (r.indices_work _ _))
  rw [← top_y]
  exact (top_add (f := r.d r.eta) (g := r.y r.phi)
    (smAct r.frame.sB r.ordW.sm) (smAct r.frame.sL r.ordU.sm)).symm.merge p

theorem damp_next (j) : Soft (r.damp j) (r.I j) (r.nextLoss j) := by
  have k : r.J j =O[sweep] r.nextLoss j :=
    left (r.pJ _) (mul_nonneg (mul_nonneg r.pS r.pK) (abs_nonneg _))
  exact (Soft.of_O (isBigO_refl _ _)).add (Soft.of_o (tiny_times r.tS k))

namespace Complete

variable {r}

theorem magneticW (p : r.Complete j) : r.trace (r.d r.eta) j =O[sweep] r.damp j := by
  have e : 2 ≤ j := (by decide : 2 ≤ 5).trans p.high
  have v := over_sum (r.wm (Nat.zero_le j)) (r.wm e)
  rw [add_add_add_comm,add_comm] at v
  exact remove_cost p.excess v

theorem realW (p : r.Complete j) (d : r.Harmonic (j+1)) :
    Modulo (r.damp j) (r.rate r.eta j) (r.here r.h*(r.κ*r.Z (j+1))) := by
  have e : 2 ≤ j := (by decide : 2 ≤ 5).trans p.high
  have k := split_trace r.ordW p.belowW e
  have h := r.YW d e
  have m : Modulo (r.damp j)
      (r.here r.h*(r.top r.eta (j+1) 1+r.top r.eta (j+1) 3))
      (r.here r.h*(r.κ*r.Z (j+1))) := by
    unfold Modulo
    rw [← mul_sub]
    exact (prod (isBigO_refl _ _) h).trans r.h_next
  exact (k.trans ((Modulo.zero (times p.magneticW r.q_unit.1)).add m)).eq (zero_add _)

theorem second (p : r.Complete j) (d : r.Harmonic (j+1)) :
    Soft (prime (r.F j)) (r.I j) (r.nextLoss j) := by
  have e : 2 ≤ j := (by decide : 2 ≤ 5).trans p.high
  have k := ((r.damp_next _).pre (p.realW d)).add (r.next_drift e)
  rw [sub_add_cancel] at k
  exact k.pre ((times (isBigO_refl _ _) r.q_unit.1).congr' (r.rate_F _).symm
    (EventuallyEq.refl _ _))

end Complete
end Run

end
end QS.CoreZero.Orbit
