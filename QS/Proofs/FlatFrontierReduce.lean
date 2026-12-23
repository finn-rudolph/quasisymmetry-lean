module

public import QS.Defs.FlatCollar
import QS.Proofs.ZeroJoinLeaves
import QS.Proofs.ZeroJoinTorus
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A slab without departure gives the continuation.

If `F_τ = 0` then `Z = R` on the slab `D_τ = χ([0, τ] × ℝ²)`. There `RΨ = ⟨B × Z, Z⟩ = 0`, so
`Ψ` is rotation invariant, `ψ = Ψ` and `Ψ ∘ χ = ψ` on the strip. The image `χ((-τ, τ) × ℝ²)`
is open (inverse function theorem) and contains the join `S_0`, so it contains the full leaves
of labels near `t₀` (`leaves_subset_of_open`). A leaf with label `t > t₀` is connected, meets
`χ((0, τ) × ℝ²)` (intermediate values of `s` along `r ↦ χ(r, 0, 0)`) and does not meet
`χ([0, τ) × ℝ²)` outside `χ((0, τ) × ℝ²)` (there `Ψ = ψ(t) > 0`); so it lies in the open half
`χ((0, τ) × ℝ²) ⊆ D_τ`. With the known side below, `Z = R` on every full leaf near `t₀`. -/

public section

namespace QS.FlatCollar

open Set Filter Topology
open scoped ContDiff

variable {d : FlatCollar}

private theorem mem_box {r m φ : ℝ} (h1 : -d.ε ≤ r) (h2 : r ≤ d.ε) :
    ((r, m, φ) : ℝ × ℝ × ℝ) ∈ d.box :=
  ⟨⟨h1, h2⟩, mem_univ _⟩

private theorem strip_box (hv : d.Valid) {τ : ℝ} (hτ : τ ≤ d.ε) {u : ℝ × ℝ × ℝ}
    (hu : u ∈ strip τ) : u ∈ d.box :=
  ⟨⟨by linarith [hu.1.1, hv.width], hu.1.2.trans hτ⟩, mem_univ _⟩

private theorem chart_mem_V (hv : d.Valid) {u : ℝ × ℝ × ℝ} (hu : u ∈ d.box) : d.χ u ∈ d.V :=
  hv.sub (hv.chart u hu).2.2.1

private theorem isOpen_image_Ioo (hv : d.Valid) {a b : ℝ} (ha : -d.ε ≤ a) (hb : b ≤ d.ε) :
    IsOpen (d.χ '' (Ioo a b ×ˢ (univ : Set (ℝ × ℝ)))) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have hbox : u ∈ d.box := ⟨⟨ha.trans hu.1.1.le, hu.1.2.le.trans hb⟩, mem_univ _⟩
  obtain ⟨hcd, hbij, -⟩ := hv.chart u hbox
  have hdiff : DifferentiableAt ℝ d.χ u := hcd.differentiableAt (by simp)
  have hs : HasStrictFDerivAt d.χ (fderiv ℝ d.χ u) u :=
    hcd.hasStrictFDerivAt hdiff.hasFDerivAt (by simp)
  have hmap := hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hbij.2)
  rw [← hmap]
  exact image_mem_map ((isOpen_Ioo.prod isOpen_univ).mem_nhds hu)

private theorem eq_of_F_eq_zero (hv : d.Valid) {τ : ℝ} (hτ : τ ∈ Ioc 0 d.ε) (hF : d.F τ = 0)
    {x : E3} (hx : x ∈ d.slab τ) : d.Z x = rotationField d.o d.e x := by
  have h : ‖d.departure x‖ ≤ d.F τ := (hv.maximum τ hτ).2 ⟨x, hx, rfl⟩
  rw [hF] at h
  have h0 : d.Z x - rotationField d.o d.e x = 0 := norm_le_zero_iff.1 h
  exact sub_eq_zero.1 h0

private theorem rotate_mem_slab (hv : d.Valid) {τ : ℝ} (hτ : τ ≤ d.ε) {x : E3}
    (hx : x ∈ d.slab τ) (φ : ℝ) : rotatePoint d.o d.e φ x ∈ d.slab τ := by
  obtain ⟨⟨r, m, φ₀⟩, hu, rfl⟩ := hx
  have hr : r ∈ Icc (-d.ε) d.ε := ⟨by linarith [hu.1.1, hv.width], hu.1.2.trans hτ⟩
  refine ⟨(r, m, φ + φ₀), ⟨hu.1, mem_univ _⟩, ?_⟩
  rw [hv.rotation r hr m (φ + φ₀), hv.rotation r hr m φ₀,
    rotatePoint_add hv.frontier.unit]

private theorem slab_mem_V (hv : d.Valid) {τ : ℝ} (hτ : τ ≤ d.ε) {x : E3} (hx : x ∈ d.slab τ) :
    x ∈ d.V := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact chart_mem_V hv (strip_box hv hτ hu)

/-- Where `Z = R`, the primitive is rotation invariant: `RΨ = ⟨B × Z, Z⟩ = 0`. -/
private theorem Ψ_rotate (hv : d.Valid) {τ : ℝ} (hτ : τ ∈ Ioc 0 d.ε) (hF : d.F τ = 0) {x : E3}
    (hx : x ∈ d.slab τ) (φ : ℝ) : d.Ψ (rotatePoint d.o d.e φ x) = d.Ψ x := by
  have he := hv.frontier.unit
  have hV : IsOpen d.V := hv.frontier.band.label.isOpen
  have hg : ∀ φ, HasDerivAt (fun φ => d.Ψ (rotatePoint d.o d.e φ x))
      (fderiv ℝ d.Ψ (rotatePoint d.o d.e φ x)
        (rotationField d.o d.e (rotatePoint d.o d.e φ x))) φ := by
    intro φ
    have hyV := slab_mem_V hv hτ.2 (rotate_mem_slab hv hτ.2 hx φ)
    have hdiff : DifferentiableAt ℝ d.Ψ (rotatePoint d.o d.e φ x) :=
      (hv.primitive.smooth.contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)
    exact hdiff.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_rotatePoint he x φ)
  have hzero : ∀ φ, deriv (fun φ => d.Ψ (rotatePoint d.o d.e φ x)) φ = 0 := by
    intro φ
    have hy := rotate_mem_slab hv hτ.2 hx φ
    rw [(hg φ).deriv, fderiv_eq_inner_gradient,
      hv.primitive.gradient_eq _ (slab_mem_V hv hτ.2 hy), ← eq_of_F_eq_zero hv hτ hF hy]
    exact inner_cross_self_right _ _
  have := is_const_of_deriv_eq_zero (fun φ => (hg φ).differentiableAt) hzero φ 0
  simpa only [rotatePoint_zero] using this

/-- On the strip without departure, `Ψ ∘ χ` is the first coordinate. -/
private theorem Ψ_chart (hv : d.Valid) {τ : ℝ} (hτ : τ ∈ Ioc 0 d.ε) (hF : d.F τ = 0)
    {u : ℝ × ℝ × ℝ} (hu : u ∈ strip τ) : d.Ψ (d.χ u) = u.1 := by
  have hm := (hv.chart u (strip_box hv hτ.2 hu)).2.2.2.1
  rw [← hm]
  have hx : d.χ u ∈ d.slab τ := ⟨u, hu, rfl⟩
  unfold mean actionMean
  simp_rw [Ψ_rotate hv hτ hF hx]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [Real.pi_pos.ne']

private theorem exists_strictMono (hv : d.Valid) :
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ d.I ∧ ∀ x ∈ d.V, d.Ψ x = ψ (d.s x) := by
  obtain ⟨ψ, -, hψd, hΨ⟩ := hv.radial
  refine ⟨ψ, ?_, hΨ⟩
  have hI := hv.frontier.band.label
  refine strictMonoOn_of_deriv_pos (convex_iff_ordConnected.2 hI.interval_connected)
    (fun t ht => (hψd t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [hI.interval_open.interior_eq] at ht
  rw [(hψd t ht).deriv]
  exact hv.positive t ht

/-- If the departure vanishes on some slab `D_τ`, `τ > 0`, the rotation match
continues across the join. -/
theorem continues_of_F_eq_zero (hv : d.Valid) (h : ∃ τ ∈ Ioc 0 d.ε, d.F τ = 0) :
    FrontierSetting.Continues d.V d.s d.I d.Z d.o d.e d.t₀ := by
  obtain ⟨τ, hτ, hF⟩ := h
  have hε := hv.width
  have band := hv.frontier.band
  have L := band.label
  have ht₀ := hv.frontier.mem
  obtain ⟨ψ, hψ, hΨψ⟩ := exists_strictMono hv
  have hτ0 := hτ.1
  have hτε := hτ.2
  -- open chart images
  have hO : IsOpen (d.χ '' (Ioo (-τ) τ ×ˢ (univ : Set (ℝ × ℝ)))) :=
    isOpen_image_Ioo hv (by linarith) hτε
  have hOp : IsOpen (d.χ '' (Ioo 0 τ ×ˢ (univ : Set (ℝ × ℝ)))) :=
    isOpen_image_Ioo hv (by linarith) hτε
  have hOn : IsOpen (d.χ '' (Ioo (-τ) 0 ×ˢ (univ : Set (ℝ × ℝ)))) :=
    isOpen_image_Ioo hv (by linarith) (by linarith)
  have hdisj : Disjoint (d.χ '' (Ioo 0 τ ×ˢ (univ : Set (ℝ × ℝ))))
      (d.χ '' (Ioo (-τ) 0 ×ˢ (univ : Set (ℝ × ℝ)))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', hEq⟩
    have hb : u ∈ d.box := ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, mem_univ _⟩
    have hb' : u' ∈ d.box := ⟨⟨by linarith [hu'.1.1], by linarith [hu'.1.2]⟩, mem_univ _⟩
    have := ((hv.fibers u' hb' u hb).1 hEq).1
    linarith [hu.1.1, hu'.1.2]
  have hSO : leaf d.V d.s d.t₀ ⊆ d.χ '' (Ioo (-τ) τ ×ˢ (univ : Set (ℝ × ℝ))) := by
    rw [← hv.central]
    rintro _ ⟨u, hu, rfl⟩
    have : u.1 = 0 := le_antisymm hu.1.2 hu.1.1
    exact ⟨u, ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩
  obtain ⟨δ₁, hδ₁, hleaf⟩ := leaves_subset_of_open band ht₀ hO hSO
  -- the reference points on the curve r ↦ χ(r, 0, 0)
  have hx₀ : d.χ (0, 0, 0) ∈ leaf d.V d.s d.t₀ := by
    rw [← hv.central]; exact ⟨(0, 0, 0), ⟨⟨le_rfl, le_rfl⟩, mem_univ _⟩, rfl⟩
  have hψ₀ : ψ d.t₀ = 0 := by
    rw [← hx₀.2, ← hΨψ _ hx₀.1]; exact hv.centered _ hx₀
  have hx₁V : d.χ (τ / 2, 0, 0) ∈ d.V := chart_mem_V hv (mem_box (by linarith) (by linarith))
  have ht₁I : d.s (d.χ (τ / 2, 0, 0)) ∈ d.I := by
    rw [← L.image_eq]; exact ⟨_, hx₁V, rfl⟩
  have hψ₁ : ψ (d.s (d.χ (τ / 2, 0, 0))) = τ / 2 := by
    rw [← hΨψ _ hx₁V]
    exact Ψ_chart hv hτ hF (u := (τ / 2, 0, 0)) ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have ht₀₁ : d.t₀ < d.s (d.χ (τ / 2, 0, 0)) := by
    by_contra hle
    push Not at hle
    have := hψ.monotoneOn ht₁I ht₀ hle
    linarith
  obtain ⟨δI, hδI, hball⟩ := Metric.isOpen_iff.1 L.interval_open d.t₀ ht₀
  set t₁ := d.s (d.χ (τ / 2, 0, 0)) with ht₁
  set δ := min δ₁ (min (t₁ - d.t₀) δI) with hδdef
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ t₁ - d.t₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ δI := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (by linarith) hδI)
  have hEI : Ioo (d.t₀ - δ) (d.t₀ + δ) ⊆ d.I := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  refine ⟨Ioo (d.t₀ - δ) (d.t₀ + δ), ⟨hEI, isOpen_Ioo, ordConnected_Ioo,
    ⟨d.t₀, by constructor <;> linarith⟩⟩, ⟨by linarith, by linarith⟩, ?_⟩
  intro t ht
  have htI := hEI ht
  rcases lt_trichotomy t d.t₀ with hlt | heq | hgt
  · exact hv.below t ⟨htI, hlt⟩
  · subst heq
    intro x hx
    rw [← hv.central] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact eq_of_F_eq_zero hv hτ hF ⟨u, ⟨⟨hu.1.1, hu.1.2.trans hτ0.le⟩, mem_univ _⟩, rfl⟩
  · have hLO : leaf d.V d.s t ⊆ d.χ '' (Ioo (-τ) τ ×ˢ (univ : Set (ℝ × ℝ))) :=
      hleaf t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
    have hψt : 0 < ψ t := by rw [← hψ₀]; exact hψ ht₀ htI hgt
    have hcover : leaf d.V d.s t ⊆ d.χ '' (Ioo 0 τ ×ˢ (univ : Set (ℝ × ℝ))) ∪
        d.χ '' (Ioo (-τ) 0 ×ˢ (univ : Set (ℝ × ℝ))) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := hLO hx
      rcases lt_or_ge u.1 0 with hneg | hnn
      · exact Or.inr ⟨u, ⟨⟨hu.1.1, hneg⟩, mem_univ _⟩, rfl⟩
      · have hΨ := Ψ_chart hv hτ hF (u := u) ⟨⟨hnn, hu.1.2.le⟩, mem_univ _⟩
        rw [hΨψ _ hx.1, hx.2] at hΨ
        exact Or.inl ⟨u, ⟨⟨by linarith, hu.1.2⟩, mem_univ _⟩, rfl⟩
    have hne : (leaf d.V d.s t ∩ d.χ '' (Ioo 0 τ ×ˢ (univ : Set (ℝ × ℝ)))).Nonempty := by
      have hcont : ContinuousOn (fun r : ℝ => d.s (d.χ (r, 0, 0))) (Icc 0 (τ / 2)) := by
        intro r hr
        have hbox : ((r, 0, 0) : ℝ × ℝ × ℝ) ∈ d.box :=
          mem_box (by linarith [hr.1]) (by linarith [hr.2])
        have h1 : ContinuousAt d.χ (r, 0, 0) := (hv.chart _ hbox).1.continuousAt
        have h2 : ContinuousAt d.s (d.χ (r, 0, 0)) :=
          L.smooth.continuousOn.continuousAt (L.isOpen.mem_nhds (chart_mem_V hv hbox))
        have h3 : ContinuousAt (fun r : ℝ => ((r, 0, 0) : ℝ × ℝ × ℝ)) r := by fun_prop
        have h13 : ContinuousAt (fun r : ℝ => d.χ (r, 0, 0)) r :=
          ContinuousAt.comp (f := fun r : ℝ => ((r, 0, 0) : ℝ × ℝ × ℝ)) h1 h3
        exact (ContinuousAt.comp (f := fun r : ℝ => d.χ (r, 0, 0)) h2 h13).continuousWithinAt
      have hivt := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ τ / 2) hcont
      have htmem : t ∈ Icc (d.s (d.χ (0, 0, 0))) (d.s (d.χ (τ / 2, 0, 0))) := by
        rw [hx₀.2]; exact ⟨hgt.le, by linarith [ht.2]⟩
      obtain ⟨r, hr, hrt⟩ := hivt htmem
      simp only at hrt
      have hyV : d.χ (r, 0, 0) ∈ d.V :=
        chart_mem_V hv (mem_box (by linarith [hr.1]) (by linarith [hr.2]))
      have hy : d.χ (r, 0, 0) ∈ leaf d.V d.s t := ⟨hyV, hrt⟩
      refine ⟨_, hy, ?_⟩
      have hΨ := Ψ_chart hv hτ hF (u := (r, 0, 0)) ⟨⟨hr.1, by linarith [hr.2]⟩, mem_univ _⟩
      rw [hΨψ _ hyV, hrt] at hΨ
      exact ⟨(r, 0, 0), ⟨⟨by simp only at hΨ; linarith, by linarith [hr.2]⟩, mem_univ _⟩, rfl⟩
    have hsub := (L.connected t htI).isPreconnected.subset_left_of_subset_union hOp hOn hdisj
      hcover hne
    intro x hx
    obtain ⟨u, hu, rfl⟩ := hsub hx
    exact eq_of_F_eq_zero hv hτ hF ⟨u, ⟨⟨hu.1.1.le, hu.1.2.le⟩, mem_univ _⟩, rfl⟩

end QS.FlatCollar

end
