module

public import QS.Defs.NestedEquilibrium
public import QS.Proofs.JointBoozerChange
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The regular region of a nested equilibrium (step A1)

The topology that all four analytic theorems start from. Only the nesting of
the flux surfaces is used, no analyticity and no quasisymmetry.

The axis `Γ` is compact, so the regular region `U \ Γ` is open and the field
and label satisfy the frame hypotheses there. The label, extended by `0` on
the axis, is continuous on the connected solid `U`, so the attained labels
form an interval. The label is an open map with connected levels. Hence the
part of the regular region over any interval of labels is connected: an open
partition of it would descend to an open partition of the interval. -/

public section

namespace QS.Analytic

open Set Filter Topology JointBoozer
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}

/-- A magnetic axis is the image of a periodic curve, hence compact. -/
theorem isCompact_axis (h : IsMagneticAxis U Γ B) : IsCompact Γ := by
  obtain ⟨_, γ, L, hγ, hr, _⟩ := h
  rw [← hr]
  exact hγ.periodic.compact_of_continuous hγ.period_pos.ne' hγ.contDiff.continuous

/-- The regular region `U \ Γ` is open. -/
theorem isOpen_regular (h : IsNestedEquilibrium U Γ B p s) : IsOpen (U \ Γ) :=
  h.equilibrium.isOpen.sdiff (isCompact_axis h.axis).isClosed

/-- Off the compact axis, field and label satisfy the regular frame hypotheses. -/
theorem frameHyp (h : IsNestedEquilibrium U Γ B p s) : FrameHyp (U \ Γ) B s :=
  ⟨isOpen_regular h, h.equilibrium.field_smooth.mono Set.sdiff_subset, h.label.smooth,
    fun x hx => h.nonzero x hx.1, h.label.regular, h.label.tangent⟩

/-- An open solid torus is connected: its parameter domain, the line times
the open disk, is star-shaped. -/
theorem connected_solid (h : IsOpenSolidTorus U) : IsConnected U := by
  obtain ⟨F, hc, he, -⟩ := h
  have hs : StarConvex ℝ 0 solidCover := by
    intro y hy a b ha hb he
    simp only [smul_zero, zero_add, solidCover, mem_ofPred_eq, Prod.smul_snd,
      Prod.smul_fst, smul_eq_mul, mul_pow, ← mul_add] at hy ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ hb (by linarith))) hy
  rw [← he]
  exact ((hs.isPathConnected (by simp [solidCover])).isConnected).image F hc.continuousOn

/-- The label extended by `0` on the axis is continuous on the solid: the
sets `Γ ∪ {s ≤ t}` are neighbourhoods of the axis, and arbitrarily small
labels occur. -/
theorem continuousAt_extend (h : IsNestedEquilibrium U Γ B p s) {x : E3}
    (hx : x ∈ U) : ContinuousAt (Γᶜ.indicator s) x := by
  by_cases hxΓ : x ∈ Γ
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨y₀, hy₀, hlt⟩ := h.label.small ε hε
    have hin := (h.label.enclosed (s y₀) ⟨y₀, hy₀, rfl⟩).2 hxΓ
    filter_upwards [mem_interior_iff_mem_nhds.1 hin] with y hy
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hxΓ), Real.dist_eq, sub_zero]
    rcases hy with hyΓ | ⟨hyV, hyt⟩
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hyΓ), abs_zero]
      exact hε
    · rw [Set.indicator_of_mem (Set.mem_compl hyV.2), abs_of_pos (h.label.pos y hyV)]
      linarith
  · have hs : ContinuousAt s x :=
      ((frameHyp h).contDiffAt_label ⟨hx, hxΓ⟩).continuousAt
    refine hs.congr ?_
    filter_upwards [(isOpen_regular h).mem_nhds ⟨hx, hxΓ⟩] with y hy
    rw [Set.indicator_of_mem (Set.mem_compl hy.2)]

/-- The attained labels form an interval: the extended label is continuous
on the connected solid and vanishes exactly on the axis. -/
theorem ordConnected_image (h : IsNestedEquilibrium U Γ B p s) :
    Set.OrdConnected (s '' (U \ Γ)) := by
  have hU : IsPreconnected U := (connected_solid h.solid).isPreconnected
  have hcont : ContinuousOn (Γᶜ.indicator s) U := fun x hx =>
    (continuousAt_extend h hx).continuousWithinAt
  refine ⟨?_⟩
  rintro _ ⟨xa, hxa, rfl⟩ _ ⟨xb, hxb, rfl⟩ z hz
  have hsub := (hU.image _ hcont).Icc_subset
    ⟨xa, hxa.1, Set.indicator_of_mem (Set.mem_compl hxa.2) s⟩
    ⟨xb, hxb.1, Set.indicator_of_mem (Set.mem_compl hxb.2) s⟩
  obtain ⟨y, hyU, hy⟩ := hsub hz
  by_cases hyΓ : y ∈ Γ
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hyΓ)] at hy
    have := h.label.pos xa hxa
    linarith [hz.1]
  · rw [Set.indicator_of_mem (Set.mem_compl hyΓ)] at hy
    exact ⟨y, ⟨hyU, hyΓ⟩, hy⟩

/-- A function with nonzero gradient has surjective differential. -/
theorem label_surj {x : E3} (hg : gradient s x ≠ 0) : Function.Surjective (fderiv ℝ s x) := by
  intro c
  refine ⟨(c / ‖gradient s x‖ ^ 2) • gradient s x, ?_⟩
  have h : fderiv ℝ s x (gradient s x) = ‖gradient s x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, gradient, InnerProductSpace.toDual_symm_apply]
  rw [map_smul, h, smul_eq_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]

/-- A regular label is an open map: it sends open subsets of the regular
region to open sets of labels. -/
theorem open_image {V : Set E3} (hF : FrameHyp V B s) {W : Set E3} (hW : IsOpen W)
    (sub : W ⊆ V) : IsOpen (s '' W) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hs := hF.contDiffAt_label (sub hx)
  have hd := hs.hasStrictFDerivAt (hs.differentiableAt (by simp)).hasFDerivAt (by simp)
  rw [← hd.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (label_surj (hF.regular x (sub hx))))]
  exact image_mem_map (hW.mem_nhds hx)

/-- Step A1. The part of a regular region over a connected set of labels is
connected. An open partition would descend along the connected levels and
partition the set of labels. -/
theorem isPreconnected_band {V : Set E3} (hF : FrameHyp V B s)
    (hconn : ∀ t ∈ s '' V, IsConnected (leaf V s t)) {I : Set ℝ}
    (hi : IsPreconnected ((s '' V) ∩ I)) : IsPreconnected (V ∩ s ⁻¹' I) := by
  intro A C hA hC hcover ha hc
  obtain ⟨a, ⟨haV, haI⟩, haA⟩ := ha
  obtain ⟨c, ⟨hcV, hcI⟩, hcC⟩ := hc
  have hsub : (s '' V) ∩ I ⊆ s '' (V ∩ A) ∪ s '' (V ∩ C) := by
    rintro _ ⟨⟨x, hx, rfl⟩, ht⟩
    exact (hcover ⟨hx, ht⟩).imp (fun h => ⟨x, ⟨hx, h⟩, rfl⟩) (fun h => ⟨x, ⟨hx, h⟩, rfl⟩)
  obtain ⟨t, ⟨ht, htI⟩, ⟨x, ⟨hx, hxA⟩, hxt⟩, y, ⟨hy, hyC⟩, hyt⟩ :=
    hi _ _ (open_image hF (hF.isOpen.inter hA) Set.inter_subset_left)
      (open_image hF (hF.isOpen.inter hC) Set.inter_subset_left) hsub
      ⟨s a, ⟨⟨a, haV, rfl⟩, haI⟩, a, ⟨haV, haA⟩, rfl⟩
      ⟨s c, ⟨⟨c, hcV, rfl⟩, hcI⟩, c, ⟨hcV, hcC⟩, rfl⟩
  have hmem {z} (hz : z ∈ leaf V s t) : z ∈ V ∩ s ⁻¹' I :=
    ⟨hz.1, show s z ∈ I from hz.2.symm ▸ htI⟩
  obtain ⟨z, hz, hzAC⟩ := (hconn t ht).isPreconnected A C hA hC
    (fun z hz => hcover (hmem hz)) ⟨x, ⟨hx, hxt⟩, hxA⟩ ⟨y, ⟨hy, hyt⟩, hyC⟩
  exact ⟨z, hmem hz, hzAC⟩

/-- Step A1. The regular region of a nested equilibrium is connected. -/
theorem isPreconnected_regular (h : IsNestedEquilibrium U Γ B p s) : IsPreconnected (U \ Γ) := by
  simpa using isPreconnected_band (frameHyp h) h.label.connected (I := Set.univ)
    (by simpa using (ordConnected_image h).isPreconnected)

/-- The part of the regular region above a flux surface is nonempty and connected. -/
theorem connected_above (hN : IsNestedEquilibrium U Γ B p s) {b : ℝ} (hb : b ∈ s '' (U \ Γ)) :
    IsConnected {x ∈ U \ Γ | b < s x} := by
  refine ⟨?_, isPreconnected_band (frameHyp hN) hN.label.connected (I := Ioi b)
    ((ordConnected_image hN).inter ordConnected_Ioi).isPreconnected⟩
  have ho := (frameHyp hN).isOpen
  have h := (open_image (frameHyp hN) ho Subset.rfl).mem_nhds hb
  obtain ⟨t, ⟨x, hx, rfl⟩, ht⟩ := Filter.nonempty_of_mem
    (inter_mem (show s '' (U \ Γ) ∈ 𝓝[>] b from mem_nhdsWithin_of_mem_nhds h) self_mem_nhdsWithin)
  exact ⟨x, hx, ht⟩

end QS.Analytic
