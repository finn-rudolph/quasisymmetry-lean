module

public import QS.Proofs.FlatFrontierParam
public import QS.Statements.FlatFrontierEstimates
import QS.Proofs.FlatFrontierDisplace
import QS.Proofs.FlatFrontierOrbit
import QS.Proofs.ZeroJoinLeaves
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Compactness.Compact

/-! Invertibility and global injectivity on a short slab follow from the
first jet at the join and compactness. Full leaves enter the resulting open image. -/

public section

namespace QS.FlatFrontierLevel

open Set Filter Topology FlatCollar
open scoped ContDiff

theorem injOn_near_compact {K : Set E3} {G : E3 → E3} (hc : IsCompact K)
    (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ G x) (hj : ∀ x ∈ K, G x = x)
    (hd : ∀ x ∈ K, HasFDerivAt G ((ContinuousLinearEquiv.refl ℝ E3) : E3 →L[ℝ] E3) x) :
    ∃ U : Set E3, IsOpen U ∧ K ⊆ U ∧ InjOn G U ∧ ∀ x ∈ U, Function.Bijective (fderiv ℝ G x) := by
  let R := {z : E3 × E3 | G z.1 = G z.2 → z.1 = z.2}
  have hsub : K ×ˢ K ⊆ interior R := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change x ∈ K at hx
    change y ∈ K at hy
    refine mem_interior_iff_mem_nhds.mpr ?_
    by_cases h : x = y
    · subst y
      let e := (hs x hx).toOpenPartialHomeomorph G (hd x hx) (by simp)
      have hm : x ∈ e.source := (hs x hx).mem_toOpenPartialHomeomorph_source _ _
      refine mem_of_superset ((e.open_source.prod e.open_source).mem_nhds
        (show (x, x) ∈ e.source ×ˢ e.source from ⟨hm, hm⟩)) ?_
      exact fun _ hz hxy => e.injOn hz.1 hz.2 hxy
    · have hne : G x ≠ G y := by rwa [hj x hx, hj y hy]
      have ht : ContinuousAt (fun z : E3 × E3 => G z.1 - G z.2) (x,y) :=
        ((hs x hx).continuousAt.comp continuousAt_fst).sub
          ((hs y hy).continuousAt.comp continuousAt_snd)
      refine mem_of_superset (ht.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds (show G x - G y ∈ ({0} : Set E3)ᶜ from
          sub_ne_zero.mpr hne))) ?_
      exact fun _ hz hxy => (hz (sub_eq_zero.mpr hxy)).elim
  obtain ⟨A, B, ho, hp, hA, hB, hAB⟩ := generalized_tube_lemma hc hc isOpen_interior hsub
  let U := {x | (fderiv ℝ G x).IsInvertible}
  have hU : K ⊆ interior U := by
    intro x hx
    have hi : (fderiv ℝ G x).IsInvertible := ⟨_, (hd x hx).fderiv.symm⟩
    exact mem_interior_iff_mem_nhds.mpr (((hs x hx).continuousAt_fderiv (by simp)).tendsto.eventually
      hi.eventually_nhds)
  refine ⟨(A ∩ B) ∩ interior U, (ho.inter hp).inter isOpen_interior,
    subset_inter (subset_inter hA hB) hU, ?_, ?_⟩
  · intro x hx y hy he
    have hr : (x,y) ∈ R := interior_subset (hAB ⟨hx.1.1, hy.1.2⟩)
    exact hr he
  · intro x hx
    obtain ⟨e, he⟩ : (fderiv ℝ G x).IsInvertible := interior_subset hx.2
    rw [← he]
    exact e.bijective

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem levels_small {W : Set E3} (ho : IsOpen W) (hW : d.slab 0 ⊆ W) :
    ∃ b > 0, ∀ c ∈ Icc 0 b, ∀ x ∈ d.V, d.Ψ x = c → x ∈ W := by
  obtain ⟨a, t, ht⟩ := exists_labelInverse hv
  obtain ⟨δ, hδ, hδ'⟩ := leaves_subset_of_open hv.frontier.band hv.frontier.mem ho
    (hv.central ▸ hW)
  have hc := (ht.smooth 0 (by simpa using ht.width)).continuousAt
  obtain ⟨s, hs, hs'⟩ := Metric.continuousAt_iff.mp hc δ hδ
  refine ⟨min s a / 2, half_pos (lt_min hs ht.width), ?_⟩
  intro c hc' x hx he
  have hc'' : |c| < min s a := by
    rw [abs_of_nonneg hc'.1]
    exact hc'.2.trans_lt (half_lt_self (lt_min hs ht.width))
  refine hδ' (t c) ?_ ⟨hx, (ht.level c (lt_min_iff.mp hc'').2 x hx).mp he⟩
  rw [← ht.zero, ← Real.dist_eq]
  exact hs' (by simpa [Real.dist_eq] using (lt_min_iff.mp hc'').1)

namespace Param

variable {a : ℝ} {P : ℝ × E3 → E3} {G : E3 → E3} (h : Param d a P G)
include h

theorem smooth_join {x : E3} (hx : x ∈ d.slab 0) : ContDiffAt ℝ ∞ G x := by
  exact h.smooth.contDiffAt ((chi_open hv h.le).mem_nhds (image_mono (strip_region h.width) hx))

theorem join_jet (hG : ∀ i : Fin 3, d.ScalarBound 1 (fun x => G x i - x i)) :
    ∀ x ∈ d.slab 0, G x = x ∧
      HasFDerivAt G ((ContinuousLinearEquiv.refl ℝ E3) : E3 →L[ℝ] E3) x := by
  rintro _ ⟨u, hu, rfl⟩
  have hb := hv.chart u (region_box h.le (strip_region h.width hu))
  have dh := (h.smooth_join hv (show d.χ u ∈ d.slab 0 from ⟨u, hu, rfl⟩)).differentiableAt
    (by simp)
  have dc := hb.1.differentiableAt (by simp)
  constructor
  · ext i
    have hz := bound_zero hv (hG i) (mem_singleton _) hu 0
    rw [norm_iteratedFDeriv_zero, norm_eq_zero] at hz
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hz)
  · suffices he : fderiv ℝ G (d.χ u) = ((ContinuousLinearEquiv.refl ℝ E3) : E3 →L[ℝ] E3) by
      rw [← he]
      exact dh.hasFDerivAt
    ext v i
    obtain ⟨w, rfl⟩ := hb.2.1.2 v
    let T := Complex.ofRealCLM.comp (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)
    have hz := bound_zero hv (hG i) (mem_singleton _) hu 1
    rw [norm_iteratedFDeriv_one, norm_eq_zero] at hz
    have hd := T.hasFDerivAt.comp u
      ((dh.hasFDerivAt.comp u dc.hasFDerivAt).sub dc.hasFDerivAt)
    have hz' := hd.fderiv.symm.trans hz
    have he := DFunLike.congr_fun hz' w
    change ((fderiv ℝ G (d.χ u) (fderiv ℝ d.χ u w) i - fderiv ℝ d.χ u w i : ℝ) : ℂ) = 0 at he
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp he)

theorem diffeo (hG : ∀ i : Fin 3, d.ScalarBound 1 (fun x => G x i - x i)) :
    ∃ b > 0, b < a ∧ InjOn G (d.slab b) ∧ (∀ x ∈ d.slab b, Function.Bijective (fderiv ℝ G x)) ∧
      (∀ c ∈ Icc 0 b, G '' {x ∈ d.slab b | d.mean x = c} = {y ∈ d.V | d.Ψ y = c}) ∧
        ∀ x ∈ d.slab 0, G x = x := by
  have hj := h.join_jet hv hG
  obtain ⟨U, ho, hU, hi, hd⟩ := injOn_near_compact (compact_slab hv le_rfl hv.width.le)
    (fun _ hx => h.smooth_join hv hx) (fun x hx => (hj x hx).1) (fun x hx => (hj x hx).2)
  obtain ⟨s, hs, -, hsU⟩ := slab_small hv ho hU
  have hW : d.slab 0 ⊆ interior (G '' (d.χ '' region a)) := by
    intro x hx
    have hjx := hj x hx
    refine mem_interior_iff_mem_nhds.mpr ?_
    have he := ((h.smooth_join hv hx).hasStrictFDerivAt hjx.2 (by simp)).map_nhds_eq_of_equiv
    rw [hjx.1] at he
    rw [← he]
    exact image_mem_map ((chi_open hv h.le).mem_nhds (image_mono (strip_region h.width) hx))
  obtain ⟨t, ht, ht'⟩ := levels_small hv isOpen_interior hW
  let b := min (a/2) (min s t)
  have hb : 0 < b := lt_min (half_pos h.width) (lt_min hs ht)
  have hba : b < a := (min_le_left _ _).trans_lt (half_lt_self h.width)
  have hbs : b ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hbt : b ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : d.slab b ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    exact hsU ⟨u, ⟨⟨hu.1.1, hu.1.2.trans hbs⟩, trivial⟩, rfl⟩
  refine ⟨b, hb, hba, hi.mono hsub, fun x hx => hd x (hsub hx), ?_, fun x hx => (hj x hx).1⟩
  intro c hc
  ext y
  constructor
  · rintro ⟨_, ⟨⟨u, hu, rfl⟩, he⟩, rfl⟩
    have hr := strip_region hba hu
    obtain ⟨hm, hl⟩ := h.maps_level hv hr
    exact ⟨hm, hl.trans (((hv.chart u (region_box h.le hr)).2.2.2.1).symm.trans he)⟩
  · rintro ⟨hy, he⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ :=
      interior_subset (ht' c ⟨hc.1, hc.2.trans hbt⟩ y hy he)
    have hu' := (h.maps_level hv hu).2.symm.trans he
    refine ⟨d.χ u, ⟨⟨u, ⟨by rwa [hu'], trivial⟩, rfl⟩, ?_⟩, rfl⟩

    exact (hv.chart _ (region_box h.le hu)).2.2.2.1.trans hu'

end Param

end QS.FlatFrontierLevel
