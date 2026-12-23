module

public import QS.Proofs.CoreZeroGainTransport
public import QS.Proofs.CoreZeroGainRealCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The first trace and the leading binormal error in the second.
Neither estimate uses a lower bound on κ. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {j m : ℕ}

theorem zm (e : m ≤ j) : Modulo (r.damp j) (r.top (r.d r.psi) j m)
    (r.top r.eta j m) := by
  have a := r.ordU.mul (r.fixed_sm r.sB₁)
  have b := r.ordZ.mul (r.fixed_sm r.sB₂)
  have p := (r.equationZ.test (a := r.damp j) (r.indices j m)).trans
    ((top_add (r.ordW.add a).sm b.sm).trans ((top_add r.ordW.sm a.sm).add (Modulo.refl _)))
  have k := paid_test r.ordU (r.fixed_sm r.sB₁) r.smallB₁ (r.indices_work j m)
    (show _ + 0 = j from r.index_length e)
  have t := paid_test r.ordZ (r.fixed_sm r.sB₂) r.smallB₂ (r.indices_work j m)
    (show _ + 0 = j from r.index_length e)
  exact (p.trans (((Modulo.refl _).add (Modulo.zero k)).add (Modulo.zero t))).eq
    (by rw [add_zero,add_zero])

theorem h_next : (r.here r.h*r.I (j+1)) =O[sweep] r.damp j := by
  change (r.here r.h*(r.J j+seq (r.mass 4))) =O[sweep] r.damp j
  rw [mul_add]
  exact ((prod r.h_small.isBigO (isBigO_refl _ _)).trans (r.S_damp j)).add
    (times ((r.M_I j).trans (r.I_damp j)) (r.here_bound r.sh))

theorem first (u : r.Harm r.phi (j+1)) (e : 2 ≤ j) :
    (prime (r.E j)-r.Wt j) =O[sweep] r.damp j := by
  have b := split_trace r.ordZ ((r.ordDZ.below j).scale (r.I_damp j)) e
  have k := (prod (isBigO_refl (r.here r.h) sweep) (driftZ u e)).trans r.h_next
  have p := (((r.zm (Nat.zero_le j)).add (r.zm e)).mul r.q_unit.1).add (Modulo.zero k)
  rw [r.traceW]
  exact ((Modulo.of_event (r.rate_E j)).trans (b.trans p)).eq (by rw [add_zero]; rfl)

theorem YW (d : r.Harmonic (j+1)) (e : 2 ≤ j) :
    Modulo (r.I (j+1)) (r.top r.eta (j+1) 1 + r.top r.eta (j+1) 3)
      (r.κ*r.Z (j+1)) := by
  apply cancel_cost r.force_unit
  rw [mul_sub,← mul_assoc]
  exact IsBigO.congr' (driftW d e) (by
    filter_upwards [r.A₂_eq] with v hv
    simp only [Pi.sub_apply,Pi.mul_apply,hv]) (EventuallyEq.refl _ _)

theorem next_drift (e : 2 ≤ j) :
    Soft (r.here r.h*(r.κ*r.Z (j+1))) (r.I j) (r.nextLoss j) := by
  have m := prod r.coupling_cost (isBigO_refl (r.Z (j+1)) sweep)
  rw [add_mul] at m
  have t : (r.here r.h*(r.K*r.Z (j+1))) =o[sweep] r.nextLoss j := by
    have x : (r.here r.h*(r.K*r.Z (j+1))) =o[sweep] (r.S*(r.K*r.Z (j+1))) :=
      r.h_small.mul_isBigO (isBigO_refl _ _)
    rw [← mul_assoc r.S] at x
    refine x.trans_isBigO (smaller fun v => ?_)
    refine le_add_of_nonneg_of_le (r.pJ j v) ?_
    change |(r.S v*r.K v)*r.Z (j+1) v| ≤ (r.S v*r.K v)*|r.Z (j+1) v|
    rw [abs_mul,abs_of_nonneg (mul_nonneg (r.pS v) (r.pK v))]
  have w := times' (r.M_I j) ((r.bZ (by omega : 2 ≤ j+1)).trans (r.bJ _))
  have u := times w (r.here_bound r.sh)
  have k := prod (isBigO_refl (r.here r.h) sweep) m
  rw [mul_add] at k
  exact ((Soft.of_o t).add (Soft.of_O u)).pre k

end Run

end
end QS.CoreZero.Orbit
