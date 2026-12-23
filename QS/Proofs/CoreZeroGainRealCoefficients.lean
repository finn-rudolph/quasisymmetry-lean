module

public import QS.Proofs.CoreZeroGainSpin
import Mathlib.Analysis.Asymptotics.Theta
import QS.Proofs.AngularDefectCurrent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Replace the real pressure coefficients by their initial values.
The error stays additive even on orbits where the coupling changes sign. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def κ := r.here r.frame.coupling
def θ := -r.start r.twist
def M₄ := seq (r.mass 4)

theorem steady_mod {f : RF} (h : r.Steady f) : Modulo r.M₄ (r.here f) (r.start f) := by
  obtain ⟨C,_,k⟩ := h
  apply IsBigO.of_bound C
  apply Cylinder.whole_period.mpr
  filter_upwards [k] with i hi t ht
  rw [Real.norm_of_nonneg (show 0 ≤ r.M₄ (i,t) from r.pM _)]
  exact hi t ht

theorem angle_eq : r.K = |r.θ| := by
  funext v
  change |r.twist (r.sample v.1 0)| = |-r.twist (r.z v.1)|
  rw [r.at_zero,abs_neg]

theorem theta_cost : r.θ =Θ[sweep] r.K := by
  rw [r.angle_eq]
  exact IsTheta.of_norm_eventuallyEq (EventuallyEq.refl _ _)

theorem bθ : r.θ =O[sweep] (1:Sig) := r.theta_cost.1.trans r.bK

theorem bκ : r.κ =O[sweep] (1:Sig) := r.smallCoupling.trans r.bS

theorem bHeight : r.start r.frame.height =Θ[sweep] (1:Sig) :=
  r.start_unit r.frame.sHeight fun _ h => r.frame.height_ne h

theorem bForce : r.start r.c =Θ[sweep] (1:Sig) :=
  r.start_unit r.sC fun _ h => r.frame.force_ne h

theorem coupling_mod : Modulo r.M₄ (r.start r.frame.height*r.κ) r.θ := by
  have h : (r.here r.twist + r.here r.frame.height*r.κ) =O[sweep] r.M₄ := by
    obtain ⟨C,_,k⟩ := r.coupling_bound
    apply IsBigO.of_bound C
    apply Cylinder.whole_period.mpr
    filter_upwards [k] with i hi t ht
    rw [Real.norm_of_nonneg (show 0 ≤ r.M₄ (i,t) from r.pM _)]
    exact hi _ ht
  have v := (r.steady_mod r.steady_height).right r.bκ
  have p := r.steady_mod r.steady_binormal
  have t := (p.add v).symm.merge h
  unfold Modulo θ
  rw [sub_neg_eq_add,add_comm]
  exact t

theorem coupling_cost : r.κ =O[sweep] (r.K+r.M₄) := by
  apply cancel_cost r.bHeight
  exact (r.coupling_mod.scale (right r.pK r.pM)).merge (r.theta_cost.1.trans (left r.pK r.pM))

theorem A₂_eq : r.here r.A₂ =ᶠ[sweep] r.here r.c*r.κ := by
  apply Cylinder.whole_period.mpr
  refine Eventually.of_forall fun i t ht => ?_
  let c := r.alt (fun _ => t) (fun _ => ht)
  have d : D c.T c.pressure (c.p i) = 0 := by
    change fderiv ℝ c.pressure (c.p i) (‖c.b.B (c.p i)‖⁻¹ • c.b.B (c.p i)) = 0
    rw [map_smul,show fderiv ℝ c.pressure (c.p i) (c.b.B (c.p i)) = 0 from c.hc.action i,
      smul_zero]
  change c.line₁ (c.p i) + D c.T c.pressure (c.p i)*r.p₂ (c.p i) =
    c.normalForce (c.p i)*c.coupling (c.p i)
  rw [d,zero_mul,add_zero,c.first_line]

theorem bZ {j} (e : 2 ≤ j) : r.Z j =O[sweep] r.J j := by
  rw [r.traceZ]
  exact (r.ordZ.at_top (Nat.zero_le _)).add (r.ordZ.at_top e)

theorem bRaw {j} (e : 2 ≤ j) : r.raw j =O[sweep] r.J j :=
  (r.ordW.at_top (Nat.zero_le _)).add (r.ordW.at_top e)

end Run

end
end QS.CoreZero.Orbit
