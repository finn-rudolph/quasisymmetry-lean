module

public import QS.Statements.IsodynamicJoinFixedModes
import QS.Statements.IsodynamicJoinInputs
import QS.Proofs.IsodynamicJoinInputs
import QS.Proofs.IsodynamicFixedModesCore
import QS.Proofs.IsodynamicJoinGlue
import QS.Proofs.ZeroJoinFixed
import QS.Proofs.ZeroJoinSlab
import QS.Proofs.ZeroJoinTorus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Thickening

/-! Fixed modes (`statements/IsodynamicJoinFixedModes.md`). Reduction to the reference of
`IsodynamicJoinInputs`.

The statement allows any adapted reference `(α, U)`. Two adapted profiles agree near the
central value (`profile_eq_near`: `Ψ` is a submersion at the join, so it maps `U ∩ U'` onto a
neighbourhood of `c`, and both profiles equal `A ∘ s` there). On a thin collar the averaged
flux stays in that neighbourhood, so the five modes of `modeSize` agree (`modeSize_eq`).
`IsodynamicJoinInputs.proof` supplies a reference with inputs, and the analytic core
`IsoFixedModes.core` gives the bound for it. -/

public section

namespace QS.IsoFixedModes

open Set Metric Filter Topology
open scoped ContDiff

variable {d : IsoJoin} {α α' : ℝ → ℝ} {U U' : Set E3} {c : ℝ}

/-- **Two adapted profiles agree near the central value.** -/
theorem profile_eq_near (core : d.Core) (hc : d.Center c) (ha : d.Adapted α U)
    (ha' : d.Adapted α' U') {x₀ : E3} (hx₀ : x₀ ∈ d.S) :
    ∃ δ > 0, ∀ t, |t - c| < δ → α t = α' t := by
  have hV : IsOpen d.V := core.band.label.isOpen
  have hΨ : ContDiffAt ℝ ∞ d.Ψ x₀ :=
    core.action.primitive.smooth.contDiffAt (hV.mem_nhds hx₀.1)
  have hd : HasFDerivAt d.Ψ (fderiv ℝ d.Ψ x₀) x₀ :=
    (hΨ.differentiableAt (by simp)).hasFDerivAt
  have hs : HasStrictFDerivAt d.Ψ (fderiv ℝ d.Ψ x₀) x₀ := hΨ.hasStrictFDerivAt hd (by simp)
  have hne : fderiv ℝ d.Ψ x₀ ≠ 0 := by
    intro h0
    apply ha.nonzero x₀ (ha.inside hx₀)
    rw [gradient, h0, map_zero]
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ d.Ψ x₀ w ≠ 0 := by
    by_contra h
    exact hne (ContinuousLinearMap.ext fun w => by_contra fun hw' => h ⟨w, by simpa using hw'⟩)
  have hsurj : (fderiv ℝ d.Ψ x₀).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t => ⟨(t / fderiv ℝ d.Ψ x₀ w) • w, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  have hmap := hs.map_nhds_eq_of_surj hsurj
  have hW : U ∩ U' ∈ 𝓝 x₀ :=
    (ha.isOpen.inter ha'.isOpen).mem_nhds ⟨ha.inside hx₀, ha'.inside hx₀⟩
  have himg : d.Ψ '' (U ∩ U') ∈ 𝓝 c := by
    rw [← hc x₀ hx₀, ← hmap]
    exact image_mem_map hW
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 himg
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨y, ⟨hyU, hyU'⟩, rfl⟩ := hball (by rwa [Metric.mem_ball, Real.dist_eq])
  rw [ha.actual y hyU, ha'.actual y hyU']

/-- **On a thin collar the two profiles agree at the averaged flux.** -/
theorem collar_profile (core : d.Core) (hc : d.Center c) (ha : d.Adapted α U)
    (ha' : d.Adapted α' U') (hne : d.S.Nonempty) :
    ∃ r > 0, ∀ x ∈ cthickening r d.S, α (d.mean x) = α' (d.mean x) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ, hαα⟩ := profile_eq_near core hc ha ha' hx₀
  have hS := IsoJoin.compact core
  have hV : IsOpen d.V := core.band.label.isOpen
  obtain ⟨r₁, hr₁, hr₁V⟩ := hS.exists_cthickening_subset_open hV fun x hx => hx.1
  have hcont : ContinuousOn (orbitMean d.o d.e d.Ψ) (thickening r₁ d.S) :=
    continuousOn_orbitMean core.unit core.action.primitive.smooth.continuousOn
      (IsoJoin.rotates core) hr₁V
  have hO : IsOpen (thickening r₁ d.S ∩ orbitMean d.o d.e d.Ψ ⁻¹' ball c δ) :=
    hcont.isOpen_inter_preimage isOpen_thickening isOpen_ball
  have hSO : d.S ⊆ thickening r₁ d.S ∩ orbitMean d.o d.e d.Ψ ⁻¹' ball c δ := fun x hx =>
    ⟨self_subset_thickening hr₁ _ hx, by
      rw [mem_preimage, orbitMean_eq_of_const (IsoJoin.rotates core) hc hx]
      exact mem_ball_self hδ⟩
  obtain ⟨r, hr, hrO⟩ := hS.exists_cthickening_subset_open hO hSO
  refine ⟨r, hr, fun x hx => hαα _ ?_⟩
  have := (hrO hx).2
  rwa [mem_preimage, mem_ball, Real.dist_eq] at this

/-- **The five modes do not depend on the profile off the central value.** -/
theorem modeSize_eq (core : d.Core) {r : ℝ}
    (hsame : ∀ x ∈ cthickening r d.S, α (d.mean x) = α' (d.mean x)) {x : E3}
    (hx : x ∈ cthickening r d.S) (n : ℤ) : d.modeSize α x n = d.modeSize α' x n := by
  have horb : ∀ φ, rotatePoint d.o d.e φ x ∈ cthickening r d.S :=
    rotatePoint_mem_cthickening core.unit (IsoJoin.rotates core) hx
  have hL : ∀ φ, d.L α (rotatePoint d.o d.e φ x) = d.L α' (rotatePoint d.o d.e φ x) :=
    fun φ => by simp only [IsoJoin.L, IsoJoin.Astar, hsame _ (horb φ)]
  have hy : d.mode (d.y α) x n = d.mode (d.y α') x n := by
    unfold IsoJoin.mode
    congr 1
    funext φ
    simp only [IsoJoin.y, hL φ]
  have hP : d.mode (IsoJoin.along (d.P α) d.normal) x n =
      d.mode (IsoJoin.along (d.P α') d.normal) x n := by
    unfold IsoJoin.mode
    congr 1
    funext φ
    simp only [IsoJoin.along, IsoJoin.P, IsoJoin.pitch, hL φ]
  simp only [IsoJoin.modeSize, hy, hP]

end QS.IsoFixedModes

end

public theorem QS.IsodynamicJoinFixedModes.proof : QS.IsodynamicJoinFixedModes := by
  intro d ok hA c hc α U ha
  have core := ok.toCore
  rcases Set.eq_empty_or_nonempty d.S with hS | hne
  · refine ⟨1, one_pos, fun r _ => ⟨by rw [hS, Metric.cthickening_empty]; exact Set.empty_subset _,
      fun σ _ n _ τ _ => ⟨1, one_pos, 1, one_pos, fun ε _ x hx => ?_⟩⟩⟩
    have h := hx.1
    rw [hS, Metric.cthickening_empty] at h
    exact absurd h (Set.notMem_empty x)
  obtain ⟨α', U', -, ha', hin⟩ := QS.IsodynamicJoinInputs.proof d ok c hc
  obtain ⟨r₂, hr₂, H⟩ := QS.IsoFixedModes.core ok hA hc ha' hin
  obtain ⟨r₃, hr₃, hsame⟩ := QS.IsoFixedModes.collar_profile core hc ha ha' hne
  obtain ⟨r₄, hr₄, hr₄U⟩ :=
    (QS.IsoJoin.compact core).exists_cthickening_subset_open ha.isOpen ha.inside
  refine ⟨min r₂ (min r₃ r₄), lt_min hr₂ (lt_min hr₃ hr₄), fun r hr => ⟨?_, ?_⟩⟩
  · exact (Metric.cthickening_mono
      (hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))) _).trans hr₄U
  · intro σ hσ n hn τ hτ
    obtain ⟨C, hC, ε₀, hε₀, hb⟩ := H r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ σ hσ n hn τ hτ
    refine ⟨C, hC, ε₀, hε₀, fun ε hε x hx => ?_⟩
    have hb' := hb ε hε x hx
    dsimp only at hb' ⊢
    rwa [QS.IsoFixedModes.modeSize_eq core hsame (Metric.cthickening_mono
      (hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))) _ hx.1) n]
