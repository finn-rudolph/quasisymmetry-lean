module

public import QS.Proofs.CoreZeroGainConnection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import QS.Proofs.AngularDefectCurrent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The order-j part of the Laplacian row is small once the harmonic
pressure column is small. This is the needed refinement for D W. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

theorem p₂_zero : r.here r.p₂ =ᶠ[sweep] 0 := by
  apply Cylinder.whole_period.mpr
  refine Eventually.of_forall fun i t ht => ?_
  let a := r.alt (fun _ => t) (fun _ => ht)
  let x := r.sample i t
  have m : r.sqSpeed x ≠ 0 :=
    (r.b.fill.equilibrium.strengthSq_pos (r.frame.sub (r.point i ht))).ne'
  have d : r.frame.Smooth (r.sqSpeed⁻¹) :=
    r.sSq.inv fun _ hx => (r.b.fill.equilibrium.strengthSq_pos (r.frame.sub hx)).ne'
  have eq : EqOn (r.sqSpeed⁻¹*r.sqSpeed) (fun _ => 1) r.frame.patch :=
    fun _ hx => inv_mul_cancel₀ (r.b.fill.equilibrium.strengthSq_pos (r.frame.sub hx)).ne'
  have h := r.frame.d_eq r.L eq (r.point i ht)
  rw [r.frame.d_mul r.L d r.sSq (r.point i ht)] at h
  have q : D r.L r.sqSpeed⁻¹ (r.sample i t) = 0 := a.hc.strength i
  rw [q,zero_mul,add_zero,show D r.L (fun _ => (1:ℝ)) (r.sample i t) = 0 by simp [D]] at h
  have z := (mul_eq_zero.mp h).resolve_left (inv_ne_zero m)
  change -D r.L r.sqSpeed (r.sample i t) / _ = 0
  rw [z,neg_zero,zero_div]

theorem p₂_small : r.here r.p₂ =O[sweep] r.S :=
  (isBigO_zero _ _).congr' r.p₂_zero.symm (EventuallyEq.refl _ _)

variable {r} {j n : ℕ}

namespace Complete

theorem jetT (p : r.Complete j) : r.Jet (r.damp j) j r.tang :=
  (p.jetU.mul (r.fixed_sm r.sP₁)).add
    (small_product r.ordZ (r.fixed_sm r.sP₂) r.p₂_small rfl)

theorem jetN (p : r.Complete j) : r.Jet (r.damp j) j (r.row r.N) :=
  ((p.jetT.mul (r.fixed_sm (r.sFlow r.frame.sT r.frame.sN))).add
    (small_product r.ordV (r.fixed_sm (r.sFlow r.frame.sN r.frame.sN))
      r.smallNN' rfl)).add
        (small_product r.ordW (r.fixed_sm (r.sFlow r.frame.sL r.frame.sN)) r.smallFN rfl)

end Complete

theorem jetL (r : Run) (j) : r.Jet (r.damp j) j (r.row r.L) :=
  ((small_product r.ordT (r.fixed_sm (r.sFlow r.frame.sT r.frame.sL)) r.smallTL rfl).add
    (small_product r.ordV (r.fixed_sm (r.sFlow r.frame.sN r.frame.sL))
      r.smallFL rfl)).add
        (small_product r.ordW (r.fixed_sm (r.sFlow r.frame.sL r.frame.sL)) r.smallLL' rfl)

namespace Complete

theorem sharpen (p : r.Complete (n+1)) : r.Jet (r.damp (n+1)) n (r.lap r.phi) := by
  have a := r.sideN.cost r.ordV rfl (p.alongV (Nat.lt_succ_self n)).next
  have b := r.sideL.cost r.ordW rfl (p.alongW (Nat.lt_succ_self n)).next
  have d : r.Jet (r.damp (n+1)) n r.fourth :=
    ((((p.jetN.act r.frame.sN).add ((r.jetL _).act r.frame.sL)).add a).add b).sub
      (p.alongSource (Nat.lt_succ_self n)).next
  exact d.eq r.lapU.sm fun _ hz => (r.fourth_eq _ hz).symm

theorem extraU (p : r.Complete j) : r.Below (r.damp j) (j+1) r.phi :=
  ⟨r.ordU.sm,fun _ l => p.jetU.trim (Nat.le_of_lt_succ l)⟩

theorem excess (p : r.Complete j) :
    (r.top r.phi (j+1) 1+r.top r.phi (j+1) 3) =O[sweep] r.damp j := by
  have l := p.high
  obtain ⟨n,rfl⟩ : ∃ n, j = n+1 := ⟨j-1,by omega⟩
  have m : 1 ≤ n := by omega
  have u := top_add (a := r.damp (n+1)) (j := n) (m := 1)
    (f := r.x (r.x r.phi)) (g := r.y (r.y r.phi))
    ((r.ordU.act r.frame.sN).act r.frame.sN).sm ((r.ordU.act r.frame.sL).act r.frame.sL).sm
  rw [top_y,top_y] at u
  have b := top_x m (f := r.x r.phi) (p.extraU.next r.frame.sN)
  have c := top_x (m := 1) (j := n+1) (by omega) p.extraU
  have d : r.Jet (r.damp (n+1)) (r.indices n 1).length (r.lap r.phi) := by
    rw [r.index_length m]
    exact p.sharpen
  exact (u.trans ((b.trans c).add (Modulo.refl _))).symm.merge (d.test (r.indices_work _ _))

end Complete
end Run

end
end QS.CoreZero.Orbit
