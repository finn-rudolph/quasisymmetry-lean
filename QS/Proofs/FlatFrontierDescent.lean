module

public import QS.Defs.FlatCollar
import QS.Proofs.FlatFrontierEstimatesPhysical
import QS.Proofs.FlatFrontierEstimatesChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Compactness.Compact

/-! Local descent in the lifted product chart and uniform shrinking to the join. -/

@[expose] public section

namespace QS.FlatFrontierLevel

open Set Filter Topology FlatCollar
open scoped ContDiff

/-- Two-sided open parameter region. -/
def region (a : ℝ) : Set (ℝ × ℝ × ℝ) := {u | |u.1| < a}

theorem region_open (a : ℝ) : IsOpen (region a) :=
  isOpen_lt (continuous_abs.comp continuous_fst) continuous_const

theorem strip_region {τ a : ℝ} (h : τ < a) : strip τ ⊆ region a := by
  intro u hu
  show |u.1| < a
  rw [abs_of_nonneg hu.1.1]
  exact hu.1.2.trans_lt h

theorem region_box {d : FlatCollar} {a : ℝ} (ha : a ≤ d.ε) : region a ⊆ d.box :=
  fun u hu => ⟨⟨by linarith [(abs_lt.mp (show |u.1| < a from hu)).1],
    (abs_lt.mp (show |u.1| < a from hu)).2.le.trans ha⟩, trivial⟩

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem chi_open {a : ℝ} (ha : a ≤ d.ε) : IsOpen (d.χ '' region a) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have hc := (hv.chart u (region_box ha hu)).1
  obtain ⟨e, he⟩ := d.chart_equiv hv (region_box ha hu)
  have hd : HasFDerivAt d.χ (e : (ℝ × ℝ × ℝ) →L[ℝ] E3) u := by
    rw [he]; exact (hc.differentiableAt (by simp)).hasFDerivAt
  rw [← (hc.hasStrictFDerivAt hd (by simp)).map_nhds_eq_of_equiv]
  exact image_mem_map ((region_open a).mem_nhds hu)

/-- Smoothness in the lifted chart implies smoothness in physical space. -/
theorem descend_smooth {a : ℝ} (ha : a ≤ d.ε) {G : E3 → E3}
    (hs : ∀ u ∈ region a, ContDiffAt ℝ ∞ (G ∘ d.χ) u) :
    ContDiffOn ℝ ∞ G (d.χ '' region a) := by
  rintro _ ⟨u, hu, rfl⟩
  have hc := (hv.chart u (region_box ha hu)).1
  obtain ⟨e, he⟩ := d.chart_equiv hv (region_box ha hu)
  have hd : HasFDerivAt d.χ (e : (ℝ × ℝ × ℝ) →L[ℝ] E3) u := by
    rw [he]; exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hfg : ContDiffAt ℝ ∞ (G ∘ d.χ) (hc.localInverse hd hn (d.χ u)) := by
    rw [hc.localInverse_apply_image]; exact hs _ hu
  refine ((hfg.comp (d.χ u) (hc.to_localInverse hd hn)).congr_of_eventuallyEq ?_).contDiffWithinAt
  exact (hc.hasStrictFDerivAt hd hn).eventually_right_inverse.mono fun _ hy =>
    congrArg G hy.symm

/-- Select any representative and descend a function constant on the fibres. -/
theorem descend {a : ℝ} (ha : a ≤ d.ε) (g : ℝ × ℝ × ℝ → E3)
    (hs : ∀ u ∈ region a, ContDiffAt ℝ ∞ g u)
    (he : ∀ u ∈ region a, ∀ v ∈ region a, d.χ u = d.χ v → g u = g v) :
    ∃ G : E3 → E3, ContDiffOn ℝ ∞ G (d.χ '' region a) ∧
      ∀ u ∈ region a, G (d.χ u) = g u := by
  let G := g ∘ Function.invFunOn d.χ (region a)
  have hG (u) (hu : u ∈ region a) : G (d.χ u) = g u := by
    have hu' : d.χ u ∈ d.χ '' region a := ⟨u, hu, rfl⟩
    exact he _ (Function.invFunOn_mem hu') _ hu (Function.invFunOn_eq hu')
  refine ⟨G, descend_smooth hv ha ?_, hG⟩
  intro u hu
  apply (hs _ hu).congr_of_eventuallyEq
  filter_upwards [(region_open a).mem_nhds hu] with v hv'
  exact hG _ hv'

/-- The nonnegative slab lies in any prescribed open neighbourhood of the join
once its width is small. -/
theorem slab_small {W : Set E3} (ho : IsOpen W) (hW : d.slab 0 ⊆ W) :
    ∃ a > 0, a ≤ d.ε ∧ d.slab a ⊆ W := by
  let K := Icc 0 d.L ×ˢ Icc 0 (2 * Real.pi)
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ interior (d.χ ⁻¹' W) := by
    rintro ⟨r, m, φ⟩ ⟨hr, -⟩
    rw [mem_singleton_iff] at hr
    change r = 0 at hr
    subst r
    have hb : (0, m, φ) ∈ d.box := ⟨⟨by simpa using hv.width.le, hv.width.le⟩, trivial⟩
    exact mem_interior_iff_mem_nhds.mpr ((hv.chart _ hb).1.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (hW ⟨_, ⟨⟨le_rfl, le_rfl⟩, trivial⟩, rfl⟩)))
  obtain ⟨U, V, hU, -, hu, hv', huv⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior hsub
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu rfl))
  let a := min (δ/2) d.ε
  have ha : a ≤ d.ε := min_le_right _ _
  refine ⟨a, lt_min (by positivity) hv.width, ha, ?_⟩
  rintro _ ⟨⟨r, m, φ⟩, ⟨hr, -⟩, rfl⟩
  have hr' : r ∈ Icc (-d.ε) d.ε :=
    ⟨(neg_nonpos.mpr hv.width.le).trans hr.1, hr.2.trans ha⟩
  have hrU : r ∈ U := by
    apply hδU
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact hr.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hm : Function.Periodic (fun b => d.χ (r, b, φ)) d.L := by
    intro b
    simpa using d.chart_add_L hv (y := (r, b, φ)) ⟨hr', trivial⟩
  obtain ⟨m', hm', eq₁⟩ := hm.exists_mem_Ico₀ hv.length m
  have hp : Function.Periodic (fun b => d.χ (r, m', b)) (2 * Real.pi) := by
    intro b
    simpa using d.chart_add_two_pi hv (y := (r, m', b)) ⟨hr', trivial⟩
  obtain ⟨φ', hφ', eq₂⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos φ
  rw [eq₁, eq₂]
  change (r, m', φ') ∈ d.χ ⁻¹' W
  exact interior_subset (huv (show (r, m', φ') ∈ U ×ˢ V from
    ⟨hrU, hv' ⟨⟨hm'.1, hm'.2.le⟩, hφ'.1, hφ'.2.le⟩⟩))

end QS.FlatFrontierLevel
