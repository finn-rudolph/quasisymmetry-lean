module

public import QS.Proofs.CoreZeroStrip
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.LocalExtr
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Persistence of a strict extremum in a strip. No uniqueness of a nearby extremum is assumed,
including at a degenerate contact. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

theorem persist_min {D J : Set ℝ} {F : ℝ × ℝ → ℝ} (hf : ContinuousOn F (D ×ˢ J))
    (od : IsOpen D) (oj : IsOpen J) {q t : ℝ} (hq : q ∈ D) (ht : t ∈ J)
    (hmin : IsLocalMin (fun u => F (q,u)) t)
    (hiso : ∀ᶠ u in 𝓝[≠] t, F (q,u) ≠ F (q,t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 q, ∃ w ∈ Ioo (t-ε) (t+ε), w ∈ J ∧ IsLocalMin (fun u => F (v,u)) w := by
  rw [eventually_nhdsWithin_iff] at hiso
  have hh : ∀ᶠ u in 𝓝 t, u ∈ J ∧ u ∈ Ioo (t-ε) (t+ε) ∧ (u ≠ t → F (q,t) < F (q,u)) := by
    have e : ∀ᶠ u in 𝓝 t, F (q,t) ≤ F (q,u) := hmin
    filter_upwards [oj.mem_nhds ht, Ioo_mem_nhds (sub_lt_self t hε) (lt_add_of_pos_right t hε),
      hiso, e] with u hu hi hn he
    exact ⟨hu,hi,fun h => lt_of_le_of_ne he (Ne.symm (hn h))⟩
  obtain ⟨l,r,⟨hl,hr⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_iff.mp hh)
  obtain ⟨a,hla,ha⟩ := exists_between hl
  obtain ⟨d,hd,hdr⟩ := exists_between hr
  have sub (u) (hu : u ∈ Icc a d) : u ∈ J ∧ u ∈ Ioo (t-ε) (t+ε) ∧
      (u ≠ t → F (q,t) < F (q,u)) := inc ⟨hla.trans_le hu.1, hu.2.trans_lt hdr⟩
  have he (u) (hu : u ∈ Icc a d) (ne : u ≠ t) : ∀ᶠ v in 𝓝 q, F (v,t) < F (v,u) := by
    have h (s) (hs : s ∈ J) : ContinuousAt (fun v => F (v,s)) q :=
      (hf.continuousAt ((od.prod oj).mem_nhds (show (q,s) ∈ D ×ˢ J from ⟨hq,hs⟩))).comp (f := fun v => (v,s))
        ((continuous_id.prodMk continuous_const).continuousAt)
    exact (h t ht).eventually_lt (h u (sub u hu).1) ((sub u hu).2.2 ne)
  have ad := ha.trans hd
  filter_upwards [od.mem_nhds hq, he _ (left_mem_Icc.mpr ad.le) ha.ne,
    he _ (right_mem_Icc.mpr ad.le) hd.ne'] with v hv h1 h2
  have hc : ContinuousOn (fun u => F (v,u)) (Icc a d) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu => ⟨hv,(sub u hu).1⟩
  obtain ⟨w, hw, hwmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ad.le) hc
  have ht' : F (v,w) ≤ F (v,t) := hwmin (show t ∈ Icc a d from ⟨ha.le,hd.le⟩)
  have ha' : a < w := lt_of_le_of_ne hw.1 fun e => (h1.not_ge (e.symm ▸ ht' : F (v,a) ≤ F (v,t)))
  have hd' : w < d := lt_of_le_of_ne hw.2 fun e => (h2.not_ge (e ▸ ht' : F (v,d) ≤ F (v,t)))
  exact ⟨w,(sub _ hw).2.1,(sub _ hw).1,hwmin.isLocalMin (Icc_mem_nhds ha' hd')⟩

variable {b} {V : Set E3} (H : b.Strip V)

namespace Strip

def extremal (q t : ℝ) := IsLocalExtr (fun u => b.F (H.Y (q,u))) t

def entry (n : ℕ) := b.rowF n ∘ H.Y

theorem into : MapsTo H.Y (H.D ×ˢ H.J) b.off :=
  fun _ hp => (H.traj _ hp.1).interior hp.2

theorem smooth_entry (n : ℕ) : ContDiffOn ℝ ∞ (H.entry n) (H.D ×ˢ H.J) :=
  (b.smooth_rowF n).comp H.smooth H.into

theorem entry_deriv {q t : ℝ} (hq : q ∈ H.D) (ht : t ∈ H.J) (n : ℕ) :
    HasDerivAt (fun u => H.entry n (q,u)) (H.entry (n+1) (q,t)) t := by
  have h := H.traj q hq
  exact (dif b.off_open (b.smooth_rowF n) (h.interior ht)).hasFDerivAt.comp_hasDerivAt t
      ((h.velocity t ht).hasDerivAt (H.oj.mem_nhds ht))

theorem first_zero {q t : ℝ} (hq : q ∈ H.D) (ht : t ∈ H.J) (h : H.extremal q t) :
    H.entry 1 (q,t) = 0 :=
  (H.entry_deriv hq ht 0).deriv.symm.trans (IsLocalExtr.deriv_eq_zero h)

theorem persist (ha : MagneticTimeAnalytic) (inc : V ⊆ b.live)
    {q t : ℝ} (hq : q ∈ H.D) (ht : t ∈ H.J) (h : H.extremal q t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 q, ∃ w ∈ Ioo (t-ε) (t+ε), w ∈ H.J ∧ H.extremal v w := by
  have h0 := trajectory_isolated ha (H.traj q hq) ht (inc (H.range _ hq _ ht))
  have hc : ContinuousOn (b.F ∘ H.Y) (H.D ×ˢ H.J) :=
    b.smooth_F.continuousOn.comp H.smooth.continuousOn H.into
  rcases h with h | h
  · filter_upwards [persist_min hc H.od H.oj hq ht h h0 he] with v hv
    obtain ⟨w, hw, hy, hh⟩ := hv
    exact ⟨w, hw, hy, Or.inl hh⟩
  · have hn : ∀ᶠ u in 𝓝[≠] t, -(b.F ∘ H.Y) (q,u) ≠ -(b.F ∘ H.Y) (q,t) :=
      h0.mono fun _ hu => fun eq => hu (neg_injective eq)
    filter_upwards [persist_min hc.neg H.od H.oj hq ht h.neg hn he] with v hv
    obtain ⟨w, hw, hy, hh⟩ := hv
    refine ⟨w, hw, hy, Or.inr ?_⟩
    simpa only [Pi.neg_apply, neg_neg, Function.comp_apply] using! hh.neg

end Strip

end

end QS.CoreZero.Background
