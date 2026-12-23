module

public import QS.Proofs.CoreZeroGainRun
import QS.Proofs.CoreZeroFreeze
import QS.Proofs.AngularDefectFlow
import QS.Proofs.PrimitiveRankZero
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-! Continuity of Π₁₆ with the pair of directions treated as
parameters. Absolute bounds at arbitrary finite order are also useful
when replacing a coefficient by its initial value. -/

@[expose] public section

namespace QS.CoreZero.Orbit.Run

open Set Filter Topology CoreVariation Background
open scoped ContDiff

noncomputable section

variable (r : Run)

def jets (j i : ℕ) := r.b.jetOrbit j (r.z i)
def lower (j i : ℕ) : Wave := fun t => r.jets (j-1) i t + r.mass (j-1) i

theorem jets_pos (j i t) : 0 ≤ r.jets j i t := jetNorm_nonneg _
theorem cJets (j i) : ContinuousOn (r.jets j i) time :=
  (r.hw.continuous_jet (r.hz.base i) j).continuousOn
theorem lower_pos (j i t) : 0 ≤ r.lower j i t :=
  add_nonneg (r.jets_pos _ _ _) (r.positive _ _)

theorem jets_bound (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ t, r.jets n i t ≤ C := by
  let c : Cylinder.Patch := ⟨r.b,r.W,r.hw⟩
  have h := PrimitiveRank.isCompact_core c.b.fill
  obtain ⟨P,Q,a,b,i,j,w⟩ := generalized_tube_lemma h h c.op c.inc
  have m := c.hw.restrict ((a.inter b).inter c.hw.open_fit)
    (subset_inter (subset_inter i j) c.hw.around) inter_subset_right
  obtain ⟨V,T,v,t,l,s,g⟩ := m.orbit_compact
  have inc : T ×ˢ T ⊆ c.U := fun _ hp => w ⟨(l hp.1).1.1,(l hp.2).1.2⟩
  obtain ⟨C,u⟩ := (t.prod t).exists_bound_of_continuousOn ((c.cJets n).mono inc)
  refine ⟨C,?_⟩
  filter_upwards [r.frame.hc.close V v.open_fit v.around] with i hi t
  change r.sample i 0 ∈ V at hi
  rw [r.at_zero] at hi
  exact (le_abs_self _).trans (u (r.z i,r.sample i t) ⟨s hi,g _ hi t⟩)

abbrev Joint (f : E3 → E3 → ℂ) :=
  ContDiffOn ℝ ∞ (Function.uncurry f) (r.frame.patch ×ˢ r.frame.patch)

theorem joint_along {f : E3 → E3 → ℂ} {X : VF} (h : r.Joint f) (s : r.frame.Smooth X) :
    r.Joint (fun x => along (X x) (f x)) := by
  have op := r.frame.op.prod r.frame.op
  have k : ContDiffOn ℝ ∞ (fun p : E3 × E3 => ((0:E3), X p.1))
      (r.frame.patch ×ˢ r.frame.patch) :=
    contDiffOn_const.prodMk (s.comp contDiffOn_fst (fun _ hp => hp.1))
  refine ((h.fderiv_of_isOpen op (by simp)).clm_apply k).congr ?_
  intro p hp
  exact (Cylinder.frozen ((h.contDiffAt (op.mem_nhds hp)).differentiableAt
    (by simp)) (X p.1)).symm

theorem joint_binormal {f : E3 → E3 → ℂ} (h : r.Joint f) (n : ℕ) :
    r.Joint (fun x => (along (r.L x))^[n] (f x)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact r.joint_along ih r.frame.sL

theorem joint_complex {f : E3 → E3 → ℂ} (h : r.Joint f) (n : ℕ) :
    r.Joint (fun x => (dzeta (r.N x) (r.L x))^[n] (f x)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ((r.joint_along ih r.frame.sN).sub
      (contDiffOn_const.mul (r.joint_along ih r.frame.sL))).div_const _

theorem sAmplitude (i : ℕ) : r.frame.Smooth (r.b.amplitude (r.z i)) := by
  have p : r.frame.Smooth (r.b.projected (r.z i)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (r.sv i)
  have h : r.Joint (fun _ => r.b.projected (r.z i)) :=
    p.comp contDiffOn_snd (fun _ hp => hp.2)
  have s := r.joint_complex (r.joint_binormal (r.joint_along h r.frame.sN) 8) 7
  exact (s.comp (contDiffOn_id.prodMk contDiffOn_id) (fun _ hx => ⟨hx,hx⟩)).div_const _

theorem cMeasure (j i) : ContinuousOn (r.measure j i) time := by
  unfold measure
  split
  · exact ((r.sAmplitude i).continuousOn.comp (r.b.core.extended.action.continuous_orbit
      (r.hw.within (r.hz.base i)).1).continuousOn (fun _ => r.point i)).norm
  · exact (r.cont (r.slot_sm (r.sv i) j 2) i).abs.add
      (r.cont (r.slot_sm (r.sv i) j 3) i).abs

theorem measure_pos (j i t) : 0 ≤ r.measure j i t := by
  unfold measure
  split <;> positivity

end
end QS.CoreZero.Orbit.Run
