module

public import QS.Proofs.CoreZeroSecondMax
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Collect the local bounds used to select a support orbit. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


structure Layer (t C : ℝ) : Prop extends b.Disk t where
  large : 1 ≤ C
  secant : ∃ u D, t < u ∧ 0 < D ∧ b.Squeeze u D
  zero : ∀ x ∈ b.Γ, b.Jbar x = 0
  bar : b.Barriers t C
  estimates : ∀ x ∈ b.solid t, fieldCurvature b.B x ≠ 0 ∧
    ‖fderiv ℝ b.X x‖ ≤ C ∧ 1 ≤ C * ‖fderiv ℝ b.X x‖ ∧ |b.Jbar x| ≤ C * size b.Ψ x

variable {b} {t r u v C : ℝ} {i : Bool} {x : E3}

theorem Layer.restrict (d : b.Layer t C) (hv : v ∈ b.I) (hl : v ≤ t) : b.Layer v C := by
  obtain ⟨u,D,hu,hd,sq⟩ := d.secant
  exact ⟨d.toDisk.restrict hv hl,d.large,⟨u,D,hl.trans_lt hu,hd,sq⟩,d.zero,
    fun i q hq h => d.bar i q hq (h.trans hl), fun _ hx => d.estimates _ (b.solid_inc hl hx)⟩

theorem Layer.pos (d : b.Layer t C) : 0 < C := zero_lt_one.trans_le d.large

theorem Layer.value (d : b.Layer t C) (hv : v ∈ b.I) (hl : v ≤ t)
    (hx : x ∈ b.face i v) : |b.Jbar x| = b.val i v := by
  obtain ⟨_,_,hu,_,sq⟩ := d.secant
  exact sq.face_eq hv (hl.trans_lt hu) hx

theorem Layer.data (d : b.Layer t C) (hn : b.NoShell r) (hr : t ≤ r) :
    (b.env t).Data C := by
  obtain ⟨u,D,hu,hd,sq⟩ := d.secant
  refine ⟨d.large,fun i _ h => ⟨d.rad_pos h.1 h.2 i,d.rad_le h.1 h.2 i⟩,
    ?_,?_,fun i _ h => d.change sq hu i h.1 h.2,?_,?_,fun _ hk =>
      d.second sq hd hu d.zero hn hr d.bar d.pos hk⟩
  · intro i v hv q hq h
    refine ⟨sub_nonneg.mpr (b.rad_mono hq.1 hv.1 i h),?_⟩
    change b.radius i v - b.radius i q ≤ b.width v - b.width q
    unfold width
    cases i <;> linarith [b.rad_mono hq.1 hv.1 true h,b.rad_mono hq.1 hv.1 false h]
  · intro i v h
    obtain ⟨x,hx,_,ex⟩ := d.big_max h.1 h.2 i
    obtain ⟨_,_,_,ey⟩ := d.little_min h.1 h.2 i
    change 0 ≤ b.val i v ∧ 0 ≤ b.grad i v ∧ 0 ≤ b.big i v ∧ 0 ≤ b.little i v
    rw [← ex,← ey,← d.value h.1 h.2 hx.1,← (d.slow_grad h.2 hx).2]
    unfold size steepness sensitivity
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  · intro i v hv A h
    apply d.bar i v hv.1 hv.2 A
    filter_upwards [h,b.left_mem hv.1] with q hq hq' hm
    exact hq ⟨hm,hq'.2.le.trans hv.2⟩
  · intro i v hv
    obtain ⟨u,hu,hv',k⟩ := (d.toDisk.restrict hv.1 hv.2).first hn (le_trans hv.2 hr) i
    exact ⟨u,⟨hu,hv'.trans hv.2⟩,hv',fun q hq => k q hq.1⟩

theorem Layer.cont_val (d : b.Layer t C) (i : Bool) :
    ContinuousOn (b.val i) (b.I ∩ Iic t) := by
  intro v hv
  have := nhdsWithin_neBot_of_mem hv
  apply tendsto_def.mpr
  intro O ho
  have test : ∀ᶠ q in 𝓝[b.I ∩ Iic t] v, ∀ y ∈ b.face i q, |b.Jbar y| ∈ O := by
    apply d.transfer (l := 𝓝[b.I ∩ Iic t] v) hv.1 hv.2 i nhdsWithin_le_nhds self_mem_nhdsWithin
    intro q y x _ _ hx lim
    have h := b.sj.continuousOn.continuousAt (b.fill.equilibrium.isOpen.mem_nhds hx.1.1.1)
    exact (h.tendsto.comp lim).abs.eventually
      (show O ∈ 𝓝 |b.Jbar x| by rwa [d.value hv.1 hv.2 hx])
  filter_upwards [test,self_mem_nhdsWithin] with q hq hm
  obtain ⟨y,hy⟩ := d.faces hm.1 hm.2 i
  change b.val i q ∈ O
  rw [← d.value hm.1 hm.2 hy]
  exact hq y hy

end

end QS.CoreZero.Background
