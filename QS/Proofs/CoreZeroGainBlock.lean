module

public import QS.Proofs.CoreZeroGainHere
public import QS.Proofs.CoreZeroGainGood
import QS.Proofs.CoreZeroAlong
import QS.Proofs.CoreZeroTraceRows
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The whole transverse block of the magnetic derivative is small.
We retain the skew entries, which need the axial spin estimate. -/

@[expose] public section

namespace QS.CoreZero

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Frame

variable (c : Frame)

theorem divide_height {f : RF} (h : c.Small (c.height*f)) : c.Small f := by
  have m := c.sHeight.inv (fun _ hx => c.height_ne hx)
  refine Small.congr (c := c) (c.prod_bound m (g := c.s) h) ?_
  intro x hx
  simp only [Pi.mul_apply,Pi.inv_apply,inv_mul_cancel_left₀ (c.height_ne hx)]

theorem normal_block {X : VF} (s : c.Smooth X) (h : c.Small (dot c.N (D X c.b.K))) :
    c.Small (dot c.N (D X c.b.B)) := by
  have v := (c.flux_one.drift s c.sN c.flux_one.normal).size
  have u : c.Small (c.speed*dot c.N (D X c.b.K)) := c.prod_bound c.sSpeed (g := c.s) h
  refine c.divide_height (((v.add u).sub (c.small_twice X s c.sL)).congr ?_)
  intro x hx
  change _ - D X c.v x = _
  rw [c.d_v hx]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

theorem binormal_block {X : VF} (s : c.Smooth X) (h : c.Small (dot c.L (D X c.b.K))) :
    c.Small (dot c.L (D X c.b.B)) := by
  have v := (c.flux_one.drift s c.sL c.flux_one.binormal).size
  have u : c.Small (c.speed*dot c.L (D X c.b.K)) := c.prod_bound c.sSpeed (g := c.s) h
  refine c.divide_height ((((c.small_twice X s c.sN).add u).add v).congr ?_)
  intro x hx
  simp only [Pi.add_apply,Pi.mul_apply]
  change D X c.u x + _ + _ = _
  rw [c.d_u hx]
  ring

theorem small_NN : c.Small (dot c.N (D c.N c.b.B)) :=
  c.normal_block c.sN ((c.low_lossEntry c.hc.bounded c.sN c.sN).size.congr
    fun _ _ => (c.kNN _).symm)

theorem small_NL : c.Small (dot c.N (D c.L c.b.B)) :=
  c.normal_block c.sL (((c.low_lossEntry c.hc.bounded c.sL c.sN).size.sub
    c.flux_one.spin.size).congr fun _ hx => (c.kLN hx).symm)

theorem small_LN : c.Small (dot c.L (D c.N c.b.B)) :=
  c.binormal_block c.sN (((c.low_lossEntry c.hc.bounded c.sN c.sL).size.add
    c.flux_one.spin.size).congr fun _ hx => (c.kNL hx).symm)

theorem small_LL : c.Small (dot c.L (D c.L c.b.B)) :=
  c.binormal_block c.sL ((c.low_lossEntry c.hc.bounded c.sL c.sL).size.congr
    fun _ _ => (c.kLL _).symm)

end Frame

namespace Orbit.Run

variable (r : Run)

theorem small {f : RF} (s : r.frame.Smooth f)
    (h : ∀ t (ht : Phases t), (r.alt t ht).Small f) :
    r.here f =O[sweep] r.S := by
  obtain ⟨C,_,k⟩ := uniform (s := r.σ) (r.cont s) (by
    intro t ht
    refine (show (r.alt t ht).test f =O[atTop] (r.alt t ht).s from h t ht).trans ?_
    obtain ⟨B,_,d⟩ := r.uniform_size
    apply IsBigO.of_bound B
    filter_upwards [d] with i hi
    rw [Frame.s,norm_sizes,Complex.norm_real,Real.norm_of_nonneg (r.s_nonneg _)]
    exact hi _ (ht _))
  exact IsBigO.of_bound C (Cylinder.whole_period.mpr k)

theorem smallNN : r.here (dot r.N (D r.N r.b.B)) =O[sweep] r.S :=
  r.small (r.frame.prod r.frame.sN (r.frame.dir r.frame.sB r.frame.sN))
    fun _ ht => (r.alt _ ht).small_NN

theorem smallNL : r.here (dot r.N (D r.L r.b.B)) =O[sweep] r.S :=
  r.small (r.frame.prod r.frame.sN (r.frame.dir r.frame.sB r.frame.sL))
    fun _ ht => (r.alt _ ht).small_NL

theorem smallLN : r.here (dot r.L (D r.N r.b.B)) =O[sweep] r.S :=
  r.small (r.frame.prod r.frame.sL (r.frame.dir r.frame.sB r.frame.sN))
    fun _ ht => (r.alt _ ht).small_LN

theorem smallLL : r.here (dot r.L (D r.L r.b.B)) =O[sweep] r.S :=
  r.small (r.frame.prod r.frame.sL (r.frame.dir r.frame.sB r.frame.sL))
    fun _ ht => (r.alt _ ht).small_LL

theorem smallCoupling : r.here r.frame.coupling =O[sweep] r.S :=
  r.small r.frame.sCoupling fun _ ht => (r.alt _ ht).coupling_small

end Orbit.Run
end
end QS.CoreZero
