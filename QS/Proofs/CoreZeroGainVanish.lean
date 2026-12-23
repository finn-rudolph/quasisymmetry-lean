module

public import QS.Proofs.CoreZeroGainAdjust
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A smooth coefficient vanishing along a run vanishes on the
entire core orbit. The property persists after magnetic differentiation. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {a : RF} {x : E3}

theorem nearCore : Tendsto (fun v : Idx => r.sample v.1 v.2) sweep (𝓝ˢ r.b.Γ) := by
  intro V hV
  obtain ⟨U,op,inc,sub⟩ := mem_nhdsSet_iff_exists.mp hV
  apply Cylinder.whole_period.mpr
  apply all_phases
  intro t ht
  exact ((r.hz.crit t ht).close U op inc).mono fun _ h => sub h

variable {r}

theorem Vanish.of_core (s : r.frame.Smooth a) (e : ∀ x ∈ r.b.Γ, a x = 0) :
    r.Vanish a := by
  have h : Tendsto a (𝓝ˢ r.b.Γ) (𝓝 0) := by
    intro V hV
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    exact s.continuousOn.continuousAt (r.frame.op.mem_nhds (r.frame.core hx)) (by rwa [e x hx])
  exact ⟨s,h.comp r.nearCore⟩

theorem Vanish.from_signal (s : r.frame.Smooth a) (e : r.here a =ᶠ[sweep] 0) : r.Vanish a :=
  ⟨s,(tendsto_const_nhds (x := (0:ℝ))).congr' e.symm⟩

theorem Vanish.onCore (p : r.Vanish a) (h : x ∈ r.b.Γ) : a x = 0 := by
  obtain ⟨y,hy,φ,up,l,_⟩ := r.extract (P := fun _ => True) (Eventually.of_forall fun _ => trivial).frequently
  have g : x ∈ range (fun t => r.b.Φ t y) := r.b.core.orbit y hy ▸ h
  obtain ⟨t,rfl⟩ := g
  have u := r.b.fill.axis.1 hy
  have b : Function.Periodic (fun v => r.b.Φ v y) period := r.b.core.extended.action.add_period u
  obtain ⟨v,hv,k⟩ := b.exists_mem_Ico₀ period_pos t
  change r.b.Φ t y = r.b.Φ v y at k
  change r.b.Φ t y ∈ r.b.Γ at h
  change a (r.b.Φ t y) = 0
  rw [k] at h ⊢
  have m : Tendsto (fun i => r.sample (φ i) v) atTop (𝓝 (r.b.Φ v y)) :=
    (r.b.core.extended.action.contDiffAt_uncurry r.b.fill.equilibrium.isOpen u v).continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := v)).prodMk_nhds l)
  have e : Tendsto (fun i => a (r.sample (φ i) v)) atTop (𝓝 0) := by
    intro V hV
    exact (up.eventually (Cylinder.whole_period.mp (p.lim hV))).mono
      (fun _ hi => hi v (Ico_subset_Icc_self hv))
  exact tendsto_nhds_unique ((p.sm.continuousOn.continuousAt
    (r.frame.op.mem_nhds (r.frame.core h))).tendsto.comp m) e

theorem Vanish.turn (p : r.Vanish a) : r.Vanish (D r.b.K a) := by
  apply Vanish.of_core (r.frame.dir p.sm r.frame.sK)
  intro x hx
  have e : (fun t => a (r.b.Φ t x)) = fun _ => 0 := funext fun _ => p.onCore
    (r.b.core.orbit x hx ▸ mem_range_self _)
  have v := r.b.core.extended.action.velocity _ (r.b.fill.axis.1 hx) 0
  rw [r.b.core.extended.action.zero _ (r.b.fill.axis.1 hx)] at v
  have h : HasDerivAt (fun t => a (r.b.Φ t x)) (D r.b.K a x) 0 := by
    have d := r.frame.df p.sm (r.frame.core hx)
    rw [← r.b.core.extended.action.zero _ (r.b.fill.axis.1 hx)] at d
    have k := d.hasFDerivAt.comp_hasDerivAt 0 v
    rw [r.b.core.extended.action.zero _ (r.b.fill.axis.1 hx)] at k
    exact k
  rw [e] at h
  exact h.unique (hasDerivAt_const _ _)

theorem vanishG (r : Run) : r.Vanish r.g := Vanish.from_signal r.sg r.g_zero
theorem vanishH (r : Run) : r.Vanish r.h := Vanish.small r.sh r.h_small.isBigO

theorem Vanish.magnetic (p : r.Vanish a) : r.Vanish (D r.b.B a) := by
  apply Vanish.of_core (r.frame.dir p.sm r.frame.sB)
  intro x hx
  have t := r.decompose a (r.frame.core hx)
  rw [p.turn.onCore hx,r.vanishG.onCore hx,r.vanishH.onCore hx,zero_mul,zero_mul,add_zero,
    add_zero] at t
  exact (mul_eq_zero.mp t.symm).resolve_left (r.q_ne (r.frame.core hx))

end Run


end
end QS.CoreZero.Orbit
