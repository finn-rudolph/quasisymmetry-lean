module

public import QS.Proofs.CoreZeroGainAccelerationTrace
import QS.Proofs.AngularDefectFlow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Use the K derivative of the scalar c to bound its magnetic
derivative. The change of the fitted frame costs only M₄. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

theorem turnC : r.here (D r.b.K r.c) =O[sweep] r.M₄ := by
  have c (i) : ContinuousOn (D r.b.K r.c ∘ r.sample i) time :=
    (r.frame.dir r.sC r.frame.sK).continuousOn.comp
      (r.b.core.extended.action.continuous_orbit
      (r.hw.within (r.hz.base i)).1).continuousOn (fun _ => r.point i)
  obtain ⟨C,_,k⟩ := uniform (s := r.mass 4) c (fun _ ht => (r.cost ht).force.val)
  apply IsBigO.of_bound C
  apply Cylinder.whole_period.mpr
  exact k

theorem costC : r.here (D r.b.B r.c) =O[sweep] (r.S+r.M₄) := by
  apply cancel_cost r.q_unit
  have a := r.turnC.trans (right r.pS r.pM)
  have b := times' (r.h_small.isBigO.trans (left r.pS r.pM))
    (r.here_bound (r.frame.dir r.sC r.frame.sL))
  apply (IsBigO.sub a b).congr' _ (EventuallyEq.refl _ _)
  filter_upwards [r.location,r.g_zero] with v hv h
  let x := r.sample v.1 v.2
  have q : r.g x = 0 := h
  have e := r.decompose r.c hv.2
  rw [show r.g (r.sample v.1 v.2) = 0 from q,zero_mul,add_zero] at e
  rw [← r.q_period]
  exact sub_eq_of_eq_add e

theorem mass_small : Tendsto r.M₄ sweep (𝓝 0) := by
  have b : r.mass 14 =O[atTop] (1:Seq) := by
    obtain ⟨C,k⟩ := r.jets_bound 14
    apply IsBigO.of_bound (length (fun _ => C))
    filter_upwards [k] with i hi
    rw [Real.norm_of_nonneg (r.positive _ _),Pi.one_apply,norm_one,mul_one]
    exact Orbit.mono (r.cJets 14 i) continuousOn_const fun v _ => by
      change |r.jets 14 i v| ≤ C
      rw [abs_of_nonneg (r.jets_pos _ _ _)]
      exact hi _
  have a : r.mass 4 =o[atTop] (1:Seq) := IsLittleO.trans_isBigO r.seed b
  exact ((isLittleO_one_iff ℝ).mp a).comp (show Tendsto Prod.fst sweep atTop from tendsto_fst)

theorem vanRate : r.Vanish (D r.b.B r.c) := by
  apply Vanish.of_core (r.frame.dir r.sC r.frame.sB)
  intro x hx
  have v : r.Vanish (D r.b.K r.c) := by
    have k : Tendsto r.M₄ sweep (𝓝 0) := by
      exact r.mass_small
    exact ⟨r.frame.dir r.sC r.frame.sK,r.turnC.trans_tendsto k⟩
  have t := r.decompose r.c (r.frame.core hx)
  rw [v.onCore hx,r.vanishG.onCore hx,r.vanishH.onCore hx,zero_mul,zero_mul,add_zero,
    add_zero] at t
  exact (mul_eq_zero.mp t.symm).resolve_left (r.q_ne (r.frame.core hx))

end Run


end
end QS.CoreZero.Orbit
