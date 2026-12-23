module

public import QS.Proofs.FlatFrontierLine
public import QS.Proofs.FlatFrontierProjection
import QS.Proofs.JointBoozerActionVector
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Openness of activity, constancy of the rational slope on connected
subsets and the corresponding symmetry of sigma. -/

public section

namespace QS.FrontierJets

open Set Filter Topology JointBoozer FlatCollar FlatFrontierLevel
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem sigma_shift {t : ℝ} (ht : t ∈ d.I) {v : ℝ × ℝ} (hi : Invariant d t v)
    (u : ℝ × ℝ) (a : ℝ) :
    d.sigmaA (d.X t (u+a • v)) = d.sigmaA (d.X t u) := by
  have hs := smooth_pull hv (smooth_log hv) ht
  have he : (fun b : ℝ => logField d (d.X t (u + a • v + (b-0) • d.zDir))) =
      fun b : ℝ => logField d (d.X t (u + (b-0) • d.zDir)) := by
    funext b
    rw [add_right_comm u]
    exact congrArg Real.log (hi _ a)
  have hl := line_deriv (hs (u+a • v)) d.zDir 0
  change HasDerivAt (fun b : ℝ => logField d (d.X t (u + a • v + (b-0) • d.zDir))) _ _ at hl
  rw [he] at hl
  rw [← D_log hv ht, ← D_log hv ht]
  exact hl.unique (line_deriv (hs u) d.zDir 0)

variable {a : ℝ} {T : ℝ → ℝ} (hi : LabelInverse d a T)
include hi

theorem active_witness {c : ℝ} (hc : |c| < a) (h : c ∈ d.active) :
    ∃ u j, iteratedFDeriv ℝ j d.sigmaA (d.X (T c) u) ≠ 0 := by
  obtain ⟨-,x,hx,he,j,hj⟩ := h
  have hm : x ∈ range (d.X (T c)) := by
    rw [(hv.frontier.translation.family.chart _ (hi.mem _ hc)).range_eq]
    exact ⟨hx, (hi.level _ hc x hx).mp he⟩
  obtain ⟨u,rfl⟩ := hm
  exact ⟨u,j,hj⟩

theorem active_varies {c : ℝ} (hc : |c| < a) (h : c ∈ d.active) : Varies d (T c) := by
  obtain ⟨u,j,hj⟩ := active_witness hv hi hc h
  exact varies_of_sigma hv (hi.mem _ hc) hj

theorem active_open {b : ℝ} (hba : b ≤ a) : IsOpen (d.active ∩ Ioo 0 b) := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨h,hc⟩
  have hsub {r : ℝ} (hr : r ∈ Ioo 0 b) : |r| < a := by
    rw [abs_of_pos hr.1]
    exact hr.2.trans_le hba
  obtain ⟨u,j,hj⟩ := active_witness hv hi (hsub hc) h
  have hI := hv.frontier.band.label
  have hX := hv.frontier.translation.family
  have ht := hi.mem _ (hsub hc)
  have he : ContinuousAt (fun r => d.X (T r) u) c :=
    (contDiffAt_base hI.interval_open hX ht u).continuousAt.comp
      (hi.smooth _ (hsub hc)).continuousAt
  have hm := (chart_mem (hX.chart _ ht) u).1
  have hs : ContinuousAt (fun r => iteratedFDeriv ℝ j d.sigmaA (d.X (T r) u)) c :=
    ((hv.sigma_smooth.contDiffAt (hI.isOpen.mem_nhds hm)).continuousAt_iteratedFDeriv
      (by simp)).comp (f := fun z => d.X (T z) u) he
  filter_upwards [isOpen_Ioo.mem_nhds hc, hs.eventually_ne hj] with r hr hne
  have hx := chart_mem (hX.chart _ (hi.mem r (hsub hr))) u
  exact ⟨⟨hr.1,_,hx.1,(hi.level _ (hsub hr) _ hx.1).mpr hx.2,j,hne⟩,hr⟩

theorem connected_line {b : ℝ} (hba : b ≤ a) (k : ℤ × ℤ)
    {J : Set ℝ} (hJ : J ⊆ d.active ∩ Ioo 0 b) (hc : IsPreconnected J) :
    ∃ r : ℚ, ∀ c ∈ J, Line d k (T c) r := by
  classical
  have hsub (c) (hz : c ∈ J) : |c| < a := by
    rw [abs_of_pos (hJ hz).2.1]
    exact (hJ hz).2.2.trans_le hba
  have hvar (c) (hz : c ∈ J) := active_varies hv hi (hsub c hz) (hJ hz).1
  have hex (c) (hz : c ∈ J) :=
    local_line hv (hi.mem c (hsub c hz)) (hvar c hz) k
  rcases J.eq_empty_or_nonempty with h0 | ⟨z,hz⟩
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨r, hr⟩ := hex z hz
  let f (c : ℝ) : Bool := decide (Line d k (T c) r)
  have hcon : ContinuousOn f J := by
    intro x hx
    obtain ⟨s, hs⟩ := hex x hx
    have hu : ∀ᶠ y in 𝓝 (T x), Line d k y s := Filter.Eventually.eventually_nhds hs
    have ht := (hi.smooth x (hsub x hx)).continuousAt.tendsto.eventually hu
    rw [ContinuousWithinAt, nhds_discrete Bool, Filter.tendsto_pure]
    filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with y hy hyJ
    apply decide_eq_decide.mpr
    constructor
    · intro h
      rw [line_unique (hvar y hyJ) h hy]
      exact hs
    · intro h
      rw [line_unique (hvar x hx) h hs]
      exact hy
  refine ⟨r, fun c hc' => ?_⟩
  have he := hc.constant hcon hc' hz
  have htrue : f z = true := decide_eq_true hr
  rw [htrue] at he
  exact of_decide_eq_true he

theorem line_of_flux {b : ℝ} (hba : b ≤ a) {k : ℤ × ℤ} {r : ℝ}
    {J : Set ℝ} (hJ : J ⊆ d.active ∩ Ioo 0 b) (hr : ∀ c ∈ J, Line d k (T c) r)
    {t : ℝ} (ht : t ∈ d.I) {u : ℝ × ℝ} (hu : d.Ψ (d.X t u) ∈ J) :
    Line d k t r ∧ T (d.Ψ (d.X t u)) = t := by
  have hc : |d.Ψ (d.X t u)| < a := by
    rw [abs_of_pos (hJ hu).2.1]
    exact (hJ hu).2.2.trans_le hba
  have hx := chart_mem (hv.frontier.translation.family.chart t ht) u
  have he := ((hi.level _ hc _ hx.1).mp rfl).symm.trans hx.2
  exact ⟨he ▸ hr _ hu,he⟩

end QS.FrontierJets
