module

public import QS.Proofs.CoreZeroCritical
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Proofs.PrimitiveRankZero
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactness.Compact
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Open conditions for selection. Strict inequalities survive perturbing the support point along
a critical arc, uniformly in the later choice of a phase. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

def JN (x : E3) := fderiv ℝ (current b.B b.Φ) x (normal b.B x)
def coeffX := CoreZero.slope b.A b.a b.p b.s

structure TestAt (V : Set E3) (t C ε : ℝ) (x : E3) : Prop where
  mem : x ∈ V
  speed : x ∈ b.live
  curved : fieldCurvature b.B x ≠ 0
  cut : b.s x < t
  small : ‖fderiv ℝ b.Ψ x‖ < ε * size b.Ψ x
  steep : size b.Ψ x < ε * |b.JN x|
  slope : |b.coeffX x| < C * |b.JN x|

/-- A single nonzero speed leaf and a support point suffice for each
scale. No assumption of smooth or unique extremizers. -/
def Records (t : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ V : Set E3, IsOpen V → b.Γ ⊆ V → ∀ ε : ℝ, 0 < ε →
    ∃ x ∈ b.off, b.LeafPeak x ∧ ∀ u ∈ Icc 0 period, b.TestAt V t C ε (b.Φ u x)

variable {b} {V W : Set E3} {t C ε : ℝ} {x : E3}

theorem cont_size (h : x ∈ b.U) : ContinuousAt (size b.Ψ) x := by
  have d := (b.core.extended.primitive.smooth.contDiffAt
    (b.fill.equilibrium.isOpen.mem_nhds h)).fderiv_right (m := ∞) (by simp)
  exact d.continuousAt.norm.add ((d.fderiv_right (m := 1) (by simp)).continuousAt.norm)

theorem cont_JN (hw : b.Ready W) (hx : x ∈ b.U) (hn : fieldCurvature b.B x ≠ 0) :
    ContinuousAt b.JN x := by
  have hu := b.fill.equilibrium.isOpen.mem_nhds hx
  have hd := (hw.identity.mean_smooth.contDiffAt hu).fderiv_right (m := 1) (by simp)
  have hc := (ZeroMoment.contDiffOn_fieldCurvature b.fill.equilibrium).continuousOn.continuousAt hu
  exact hd.continuousAt.clm_apply ((hc.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul hc)

theorem open_test (hw : b.Ready W) (op : IsOpen V) :
    IsOpen {x | b.TestAt V t C ε x} := by
  refine isOpen_iff_mem_nhds.mpr fun x (h : b.TestAt V t C ε x) => ?_
  have hx := h.speed.1
  have ho := b.fill.equilibrium.isOpen.mem_nhds hx.1
  have k := (ZeroMoment.contDiffOn_fieldCurvature b.fill.equilibrium).continuousOn.continuousAt ho
  have s := b.fill.label.smooth.continuousOn.continuousAt (b.off_open.mem_nhds hx)
  have d := ((b.core.extended.primitive.smooth.contDiffAt ho).fderiv_right
    (m := 1) (by simp)).continuousAt
  have a := cont_size (b := b) hx.1
  have m := (cont_JN hw hx.1 h.curved).abs
  have e : ContinuousAt b.coeffX x := (slope_diff b.fill b.core hx h.speed.2).continuousAt
  filter_upwards [op.mem_nhds h.mem,b.live_open.mem_nhds h.speed,k.eventually_ne h.curved,
    s.eventually (gt_mem_nhds h.cut),d.norm.eventually_lt (continuousAt_const.mul a) h.small,
    a.eventually_lt (continuousAt_const.mul m) h.steep,
    e.abs.eventually_lt (continuousAt_const.mul m) h.slope]
    with y hy hy' kn sy dy ay ey using ⟨hy,hy',kn,sy,dy,ay,ey⟩

theorem open_orbit (hx : x ∈ b.U) (op : IsOpen V)
    (inc : ∀ u ∈ Icc 0 period, b.Φ u x ∈ V) :
    ∃ D : Set E3, IsOpen D ∧ x ∈ D ∧ ∀ y ∈ D, ∀ u ∈ Icc 0 period, b.Φ u y ∈ V := by
  let O := (univ ×ˢ b.U) ∩ Function.uncurry b.Φ ⁻¹' V
  have ho : IsOpen O := b.core.extended.action.smooth.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod b.fill.equilibrium.isOpen) op
  have sub : Icc (0 : ℝ) period ×ˢ ({x} : Set E3) ⊆ O := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    change y = x at hy
    subst y
    exact ⟨⟨trivial,hx⟩,inc u hu⟩
  obtain ⟨I,D,_,hd,hi,hx',comb⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton ho sub
  exact ⟨D,hd,hx' (mem_singleton x),fun y hy u hu =>
    (comb (show (u,y) ∈ I ×ˢ D from ⟨hi hu,hy⟩)).2⟩

theorem Records.arc (ha : MagneticTimeAnalytic) (hw : b.Ready W)
    (op : IsOpen V) (hx : x ∈ b.off) (hp : b.LeafPeak x)
    (he : ∀ u ∈ Icc 0 period, b.TestAt (V ∩ W) t C ε (b.Φ u x)) :
    ∃ D c, b.Arc W t D c ∧ ∀ v ∈ D, ∀ u ∈ Icc 0 period, b.TestAt (V ∩ W) t C ε (b.Φ u (c v)) := by
  obtain ⟨O,oo,xo,inc⟩ := open_orbit (b := b) hx.1 (open_test hw (op.inter hw.open_fit)) he
  have point (y) (hy : y ∈ O ∩ b.U) : b.TestAt (V ∩ W) t C ε y := by
    have h : b.TestAt (V ∩ W) t C ε (b.Φ 0 y) := inc y hy.1 0 ⟨le_rfl,period_pos.le⟩
    rwa [b.core.extended.action.zero _ hy.2] at h
  obtain ⟨D,c,a,h⟩ := peak_arc ha (oo.inter b.fill.equilibrium.isOpen)
    (fun y hy => (point _ hy).speed) (fun y hy => (point _ hy).mem.2)
    (fun y hy => (point _ hy).cut) ⟨xo,hx.1⟩ hp
  exact ⟨D,c,a,fun v hv => inc _ (h v hv).1⟩

end

end QS.CoreZero.Background
