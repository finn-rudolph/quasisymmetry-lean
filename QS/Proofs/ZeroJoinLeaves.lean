module

public import QS.Defs.RegularBand
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact

/-! `ZeroPairingJoin` (`statements/ZeroPairingJoin.md`). Full regular leaves near a
given leaf lie in any open neighbourhood of it. The proof uses only compact connected levels
and `∇s ≠ 0`: a thin closed shell around the leaf has a positive gap in `s`, the levels near
`t₀` meet the inner thickening by the open mapping property of a submersion, and a connected
level cannot cross the shell. -/

public section

namespace QS

open Filter Topology Set Metric
open scoped ContDiff

/-- A nonzero real linear form is surjective. -/
private theorem range_eq_top_of_ne_zero {f : E3 →L[ℝ] ℝ} (hf : f ≠ 0) : f.range = ⊤ := by
  obtain ⟨g, hg⟩ : ∃ g, f g ≠ 0 := by
    by_contra h
    exact hf (ContinuousLinearMap.ext fun g => by_contra fun hg => h ⟨g, hg⟩)
  refine LinearMap.range_eq_top.2 fun y => ⟨(y / f g) • g, ?_⟩
  simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul]
  field_simp

/-- At a regular point the label maps neighbourhoods onto neighbourhoods. -/
theorem image_mem_nhds_of_regular {V : Set E3} {s : E3 → ℝ} (hV : IsOpen V)
    (hs : ContDiffOn ℝ ∞ s V) {x : E3} (hx : x ∈ V) (hreg : gradient s x ≠ 0) {N : Set E3}
    (hN : N ∈ 𝓝 x) : s '' N ∈ 𝓝 (s x) := by
  have hcd : ContDiffAt ℝ ∞ s x := hs.contDiffAt (hV.mem_nhds hx)
  have hdiff : DifferentiableAt ℝ s x := hcd.differentiableAt (by simp)
  have hstrict : HasStrictFDerivAt s (fderiv ℝ s x) x :=
    hcd.hasStrictFDerivAt hdiff.hasFDerivAt (by simp)
  have hne : fderiv ℝ s x ≠ 0 := by
    intro h0
    apply hreg
    simp [gradient, h0]
  rw [← hstrict.map_nhds_eq_of_surj (range_eq_top_of_ne_zero hne)]
  exact image_mem_map hN

/-- **Leaf continuity.** Every open set containing the leaf at `t₀` contains all full leaves
with label near `t₀`. -/
theorem leaves_subset_of_open {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {W : Set E3} (hW : IsOpen W)
    (hSW : leaf V s t₀ ⊆ W) : ∃ δ > 0, ∀ t, |t - t₀| < δ → leaf V s t ⊆ W := by
  have L := band.label
  set S := leaf V s t₀ with hSdef
  have hScpt : IsCompact S := L.compact t₀ ht₀
  obtain ⟨r, hr, hrW⟩ := hScpt.exists_cthickening_subset_open (hW.inter L.isOpen)
    (subset_inter hSW fun x hx => hx.1)
  have hCV : cthickening r S ⊆ V := fun x hx => (hrW hx).2
  -- the closed shell between the open and the closed thickening
  set Sh := cthickening r S \ thickening r S with hSh
  have hShc : IsCompact Sh :=
    hScpt.cthickening.diff isOpen_thickening
  have hscont : ContinuousOn s V := L.smooth.continuousOn
  have hShS : ∀ x ∈ Sh, s x ≠ t₀ := by
    intro x hx hxt
    exact hx.2 (self_subset_thickening hr S ⟨hCV hx.1, hxt⟩)
  -- a positive gap of `s` on the shell
  obtain ⟨δ₁, hδ₁, hgap⟩ : ∃ δ₁ > 0, ∀ x ∈ Sh, δ₁ ≤ |s x - t₀| := by
    rcases Sh.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by simp [he] at hx⟩
    · have hgc : ContinuousOn (fun x => |s x - t₀|) Sh :=
        ((hscont.mono fun x (hx : x ∈ Sh) => hCV hx.1).sub continuousOn_const).abs
      obtain ⟨x₁, hx₁, hmin⟩ := hShc.exists_isMinOn hne hgc
      refine ⟨|s x₁ - t₀|, abs_pos.2 (sub_ne_zero.2 (hShS x₁ hx₁)), fun x hx => hmin hx⟩
  -- the levels near `t₀` meet the open thickening
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
    obtain ⟨x, hxV, hxt⟩ := L.image_eq.symm ▸ ht₀
    exact ⟨x, hxV, hxt⟩
  have hN : thickening r S ∈ 𝓝 x₀ :=
    isOpen_thickening.mem_nhds (self_subset_thickening hr S hx₀)
  have himg := image_mem_nhds_of_regular L.isOpen L.smooth hx₀.1 (L.regular x₀ hx₀.1) hN
  rw [hx₀.2] at himg
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.1 himg
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
  have ht₁ : |t - t₀| < δ₁ := ht.trans_le (min_le_left _ _)
  have ht₂ : t ∈ ball t₀ δ₂ := by
    rw [mem_ball, Real.dist_eq]
    exact ht.trans_le (min_le_right _ _)
  obtain ⟨y, hy, hyt⟩ := hball ht₂
  have hyV : y ∈ V := hCV (thickening_subset_cthickening r S hy)
  have htI : t ∈ I := L.image_eq ▸ ⟨y, hyV, hyt⟩
  have hconn : IsPreconnected (leaf V s t) := (L.connected t htI).isPreconnected
  have hsub : leaf V s t ⊆ thickening r S ∪ (cthickening r S)ᶜ := by
    intro x hx
    by_cases hxc : x ∈ cthickening r S
    · by_cases hxt : x ∈ thickening r S
      · exact Or.inl hxt
      · exfalso
        have := hgap x ⟨hxc, hxt⟩
        rw [hx.2] at this
        linarith
    · exact Or.inr hxc
  have hdisj : Disjoint (thickening r S) (cthickening r S)ᶜ :=
    Set.disjoint_compl_right_iff_subset.2 (thickening_subset_cthickening r S)
  have hin := hconn.subset_left_of_subset_union isOpen_thickening
    isClosed_cthickening.isOpen_compl hdisj hsub ⟨y, ⟨hyV, hyt⟩, hy⟩
  exact fun x hx => (hrW (thickening_subset_cthickening r S (hin hx))).1

end QS
