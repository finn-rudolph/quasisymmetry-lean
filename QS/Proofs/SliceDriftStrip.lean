module

public import QS.Proofs.SliceDriftSmooth
public import QS.Proofs.SliceDriftSystem
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Restriction to the strength slice, including the uniform bounds on
one period and the parameter differentiation rules. -/

@[expose] public section

namespace QS.SliceDrift.Chart

open Filter Set Topology RankOne
open scoped ContDiff

noncomputable section

variable {d : Disk}

def times (d : Disk) := {t : ℝ | ((0 : ℝ),t) ∈ d.base}

theorem times_open (d : Disk) : IsOpen (times d) :=
  (base_open d).preimage (by fun_prop : Continuous (fun t : ℝ => ((0 : ℝ),t)))

theorem times_zero (hr : 0 < d.radius) : 0 ∈ times d := by
  change (0 : ℝ)^2 + 0^2 < d.radius^2
  simpa using sq_pos_of_pos hr

/-- Values outside the chart are arbitrary and never used. -/
def sample (hr : 0 < d.radius) (t l : ℝ) : Fn d →+* ℝ := by
  classical
  exact if ht : t ∈ times d then (eval (d := d) ⟨(l,0,t), trivial, ht⟩).toRingHom
    else (eval (d := d) ⟨(l,0,0), trivial, times_zero hr⟩).toRingHom

theorem sample_eq (hr : 0 < d.radius) (a : Fn d) {t : ℝ} (ht : t ∈ times d) (l : ℝ) :
    sample hr t l a = eval (d := d) ⟨(l,0,t), trivial, ht⟩ a := by
  simp [sample, ht]

theorem sample_rep (hr : 0 < d.radius) (a : Fn d) {t : ℝ} (ht : t ∈ times d) (l : ℝ) :
    sample hr t l a = rep a (l,0,t) := (sample_eq hr a ht l).trans (rep_eval _ _).symm

theorem sample_cont (hr : 0 < d.radius) (a : Fn d) :
    ContinuousOn (fun z : ℝ × ℝ => sample hr z.1 z.2 a) (times d ×ˢ univ) :=
  (((smooth a).continuousOn).comp (f := fun z : ℝ × ℝ => (z.2, (0 : ℝ), z.1))
    (by fun_prop) (fun z (hz : z ∈ times d ×ˢ (univ : Set ℝ)) => ⟨trivial,hz.1⟩)).congr fun _ hz => sample_rep hr a hz.1 _

theorem sample_per (hr : 0 < d.radius) (a : Fn d) (t : ℝ) (ht : t ∈ times d) :
    Function.Periodic (fun l => sample hr t l a) d.period := by
  intro l
  dsimp only
  rw [sample_rep hr a ht, sample_rep hr a ht]
  simpa [shift,Prod.mk_add_mk] using periodic a (l,0,t)

theorem sample_time (hr : 0 < d.radius) (a : Fn d) (t : ℝ) (ht : t ∈ times d) (l : ℝ) :
    HasDerivAt (fun x => sample hr x l a) (sample hr t l (delta d (0,0,1) a)) t := by
  rw [sample_eq hr _ ht,eval_delta]
  have hc : HasDerivAt (fun x : ℝ => (l,(0 : ℝ),x)) ((0 : ℝ),(0 : ℝ),(1 : ℝ)) t :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  refine ((diffAt a ⟨(l,0,t),trivial,ht⟩).hasFDerivAt.comp_hasDerivAt t hc).congr_of_eventuallyEq ?_
  filter_upwards [(times_open d).mem_nhds ht] with x hx
  exact sample_rep hr a hx l

theorem sample_space (hr : 0 < d.radius) (a : Fn d) (t : ℝ) (ht : t ∈ times d) (l : ℝ) :
    HasDerivAt (fun x => sample hr t x a) (sample hr t l (delta d (1,0,0) a)) l := by
  rw [sample_eq hr _ ht,eval_delta]
  have hc : HasDerivAt (fun x : ℝ => (x,(0 : ℝ),(t : ℝ))) ((1 : ℝ),(0 : ℝ),(0 : ℝ)) l :=
    (hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  refine ((diffAt a ⟨(l,0,t),trivial,ht⟩).hasFDerivAt.comp_hasDerivAt l hc).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun x => sample_rep hr a ht x

theorem sample_bounded (hr : 0 < d.radius) (a : Fn d) :
    ∃ C ≥ 0, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc 0 d.period, |sample hr t l a| ≤ C := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((times_open d).mem_nhds (times_zero hr))
  have hsub : Metric.closedBall (0 : ℝ) (δ/2) ⊆ times d :=
    (Metric.closedBall_subset_ball (by linarith)).trans hd
  have hk : IsCompact (Metric.closedBall (0 : ℝ) (δ/2) ×ˢ Icc 0 d.period) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    ((sample_cont hr a).mono (prod_mono hsub (subset_univ _)))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hδ)] with t ht l hl
  rw [← Real.norm_eq_abs]
  exact le_trans (hC (t,l) ⟨ht,hl⟩) (le_max_left _ _)

def strip (hr : 0 < d.radius) (hg : 0 < d.g) : Strip (Fn d) where
  L := d.period
  ev := sample hr
  bounded := sample_bounded hr
  U := times d
  pos := by unfold Disk.period; positivity
  op := times_open d
  mid := times_zero hr
  D := delta d (1,0,0)
  T := delta d (0,0,1)
  cont := sample_cont hr
  per := sample_per hr
  time := sample_time hr
  space := sample_space hr

end

end QS.SliceDrift.Chart
