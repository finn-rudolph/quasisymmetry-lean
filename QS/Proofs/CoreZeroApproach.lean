module

public import QS.Proofs.CoreZeroCorners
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

/-! Compactness for the support as the label changes. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


variable {b} {t v : ℝ} {i : Bool} {x : E3}

/-- A differentiable test section through a point of a given level. -/
theorem through (hx : x ∈ b.level v) :
    ∃ y : ℝ → E3, DifferentiableAt ℝ y v ∧ y v = x ∧
      ∀ᶠ q in 𝓝 v, y q ∈ b.level q := by
  obtain ⟨D,op,h,y,hy,e,hy'⟩ := label_section hx.1
  rw [hx.2] at h e
  exact ⟨y,(hy.contDiffAt (op.mem_nhds h)).differentiableAt (by simp), e,
    (op.eventually_mem h).mono fun _ hq => hy' _ hq⟩

theorem left_mem (b : Background) (hv : v ∈ b.I) :
    ∀ᶠ q in 𝓝[<] v, q ∈ b.I ∧ q < v :=
  Eventually.and (mem_nhdsWithin_of_mem_nhds (b.fill.label.interval_open.mem_nhds hv)
    : ∀ᶠ q in 𝓝[<] v, q ∈ b.I) self_mem_nhdsWithin

theorem prev (b : Background) (hv : v ∈ b.I) : ∃ u ∈ b.I, u < v := (b.left_mem hv).exists

theorem NoShell.before (h : b.NoShell t) (hv : v ∈ b.I) (hl : v ≤ t)
    {P : ℝ → Prop} (hp : ∀ᶠ q in 𝓝[<] v, P q) :
    ∃ q ∈ b.I, q < v ∧ b.a q ≠ 0 ∧ P q := by
  obtain ⟨r,hr,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ((b.left_mem hv).and hp)
  obtain ⟨q,hq,hne⟩ := h.dense (Ioo r v) ⟨fun x hx => ⟨(sub hx).1.1,hx.2.trans_le hl⟩,
    isOpen_Ioo,ordConnected_Ioo,nonempty_Ioo.mpr hr⟩
  exact ⟨q,(sub hq).1.1,hq.2,hne,(sub hq).2⟩

variable {q : ℕ → ℝ} {y : ℕ → E3}

theorem Disk.cluster (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t)
    (hq : Tendsto q atTop (𝓝 v)) (hi : ∀ᶠ n in atTop, q n ∈ b.I)
    (hy : ∀ᶠ n in atTop, y n ∈ b.face i (q n))
    (hx : x ∈ b.solid t) (lim : Tendsto y atTop (𝓝 x)) :
    x ∈ b.face i v := by
  have hs := ((b.smooth_side i).continuousOn.continuousAt
    (b.fill.equilibrium.isOpen.mem_nhds (b.solid_sub _ hx))).tendsto.comp lim
  obtain ⟨p,hp⟩ := d.faces hv hl i
  obtain ⟨z,hz,e,mem⟩ := through hp.1
  have ht : ContinuousAt (b.side i) (z v) := e.symm ▸
    (b.smooth_side i).continuousOn.continuousAt
      (b.fill.equilibrium.isOpen.mem_nhds hp.1.1.1)
  have hz' := (ht.comp hz.continuousAt).tendsto.comp hq
  rw [Function.comp_apply, e, hp.2] at hz'
  have hle : b.radius i v ≤ b.side i x := by
    apply le_of_tendsto_of_tendsto hz' hs
    filter_upwards [hi,hy,hq.eventually mem] with n hn hface hm
    exact (side_le hn i (b.level_solid _ hm)).trans_eq hface.2.symm
  have off : x ∈ b.off := by
    refine ⟨b.solid_sub _ hx, fun hg => ?_⟩
    rw [side_zero hg] at hle
    exact (d.rad_pos hv hl i).not_ge hle
  have hv' : b.s x = v := by
    apply tendsto_nhds_unique
      ((b.fill.label.smooth.continuousOn.continuousAt (b.off_open.mem_nhds off)).tendsto.comp lim)
    exact hq.congr' (hy.mono fun n hn => hn.1.2.symm)
  have level : x ∈ b.level v := ⟨off,hv'⟩
  exact ⟨level,(side_le hv i (b.level_solid _ level)).antisymm hle⟩

/-- A closed test on all limiting maximizers gives a uniform estimate
over the nearby maximizers. -/
theorem Disk.transfer (d : b.Disk t) (hv : v ∈ b.I) (hl : v ≤ t)
    (i : Bool) {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (lim : l ≤ 𝓝 v) (mem : ∀ᶠ u in l, u ∈ b.I ∧ u ≤ t)
    {P : ℝ → E3 → Prop}
    (test : ∀ (q : ℕ → ℝ) (y : ℕ → E3) x, Tendsto q atTop l →
      (∀ n, y n ∈ b.face i (q n)) → x ∈ b.face i v →
      Tendsto y atTop (𝓝 x) → ∀ᶠ n in atTop, P (q n) (y n)) :
    ∀ᶠ u in l, ∀ p ∈ b.face i u, P u p := by
  by_contra h
  have bad : ∃ᶠ u in l, ∃ p ∈ b.face i u, ¬ P u p := by
    simpa only [not_forall,exists_prop] using
      (show ∃ᶠ u in l, ¬∀ p ∈ b.face i u, P u p from not_eventually.mp h)
  obtain ⟨q,hq,hb⟩ := exists_seq_forall_of_frequently (bad.and_eventually mem)
  choose y hy hp using fun n => (hb n).1
  obtain ⟨x,hx,φ,mono,conv⟩ := (b.fill.enclosed _ d.label).1.tendsto_subseq (x := y)
    (fun n => b.solid_inc (hb n).2.2 (b.level_solid _ (hy n).1))
  have hq' := hq.comp mono.tendsto_atTop
  have face := d.cluster hv hl (hq'.mono_right lim)
    (Eventually.of_forall fun n => (hb (φ n)).2.1)
    (Eventually.of_forall fun n => hy (φ n)) hx conv
  obtain ⟨n,hn⟩ := (test _ _ _ hq' (fun n => hy (φ n)) face conv).exists
  exact hp (φ n) hn

end

end QS.CoreZero.Background
