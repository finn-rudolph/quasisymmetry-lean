module

public import QS.Statements.FlatFrontierEstimates
public import QS.Proofs.ZeroJoinMeridian
import QS.Proofs.FlatFrontierNear
import QS.Proofs.FlatFrontierDiffeo
import QS.Proofs.FlatFrontierDisplace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The level map for fixed and high modes.

* `FlatCollar.frame` is the meridian frame of `ZeroJoinMeridian` for the averaged flux
  `ψ̄ = d.mean` and pairing profile `A`.
* `FlatCollar.IsLevelMap d ε₀ G` specifies a map `G` on the slab `D_{ε₀}`.
* `FlatCollar.sigma` and `FlatCollar.sourceG` express `σ = σ_a ∘ G` and `h = h_a ∘ G` in chart
  coordinates. Their azimuthal modes `sigmaMode` and `sourceMode` are functions of `(ψ, m)`.
* `FlatFrontierLevel.exists_levelMap` supplies the map, and `FlatCollar.IsLevelMap.mono`
  restricts it to any shorter slab. The estimates hold for any such map. -/

@[expose] public section

namespace QS

namespace FlatCollar

open Set
open scoped ContDiff

noncomputable section

/-- The reference frame of the collar: the meridian of the averaged flux `ψ̄ = d.mean` with the
pairing profile `A`. Its fields are `R, ρ, b, ℓ, N, T, X, L, ω = pitch, …`. -/
def frame (d : FlatCollar) : Meridian := ⟨d.o, d.e, d.mean, d.A⟩

/-- `σ_a = Z log |B|²` (`TranslationDefect`). -/
def sigmaA (d : FlatCollar) : E3 → ℝ := translationSigma d.B d.Z

/-- A smooth map of the slab `D_{ε₀}` into the band with
1. `Ψ ∘ G = ψ̄` and `G ∘ T_φ = Φ_φ ∘ G`;
2. `G` maps `{ψ̄ = c}` diffeomorphically onto `{Ψ = c} ∩ V` for `0 ≤ c ≤ ε₀`, `G = id` on `S₀`;
3. `G - id ∈ 𝔏`;
4. `σ_a ∘ G - σ_a ∈ 𝔔` and `h_a ∘ G - h_a ∈ 𝔔`.

Here `G` is smooth on an open neighbourhood of the slab, injective on the slab and has invertible
derivative at every point of the slab. -/
structure IsLevelMap (d : FlatCollar) (ε₀ : ℝ) (G : E3 → E3) : Prop where
  width : 0 < ε₀
  le_width : ε₀ ≤ d.ε
  smooth : ∃ U : Set E3, IsOpen U ∧ d.slab ε₀ ⊆ U ∧ ContDiffOn ℝ ∞ G U
  maps : ∀ x ∈ d.slab ε₀, G x ∈ d.V
  level : ∀ x ∈ d.slab ε₀, d.Ψ (G x) = d.mean x
  equivariant : ∀ x ∈ d.slab ε₀, ∀ φ : ℝ, G (rotatePoint d.o d.e φ x) = d.Φ φ (G x)
  injective : InjOn G (d.slab ε₀)
  invertible : ∀ x ∈ d.slab ε₀, Function.Bijective (fderiv ℝ G x)
  onto : ∀ c ∈ Icc 0 ε₀, G '' {x ∈ d.slab ε₀ | d.mean x = c} = {y ∈ d.V | d.Ψ y = c}
  join : ∀ x ∈ d.slab 0, G x = x
  near : ∀ i : Fin 3, d.ScalarBound 1 (fun x => G x i - x i)
  sigma : d.ScalarBound 2 (fun x => d.sigmaA (G x) - d.sigmaA x)
  source : d.ScalarBound 2 (fun x => d.source (G x) - d.source x)

/-- `σ = σ_a ∘ G` in chart coordinates `(ψ, m, φ)`. -/
def sigma (d : FlatCollar) (G : E3 → E3) : Signal := fun y => (d.sigmaA (G (d.χ y)) : ℂ)

/-- `h = h_a ∘ G` in chart coordinates `(ψ, m, φ)`. -/
def sourceG (d : FlatCollar) (G : E3 → E3) : Signal := fun y => (d.source (G (d.χ y)) : ℂ)

/-- Azimuthal modes `σ_n(ψ, m)` obtained by taking the `n`-th Fourier coefficient in `φ` over one
turn. -/
def sigmaMode (d : FlatCollar) (G : E3 → E3) : Modes := modesOf (d.sigma G)

/-- The modes `h_n(ψ, m)`. -/
def sourceMode (d : FlatCollar) (G : E3 → E3) : Modes := modesOf (d.sourceG G)

end

/-- A level map restricts to every shorter slab. -/
theorem IsLevelMap.mono {d : FlatCollar} (hv : d.Valid) {ε₀ ε₁ : ℝ} {G : E3 → E3}
    (hG : d.IsLevelMap ε₀ G) (h₀ : 0 < ε₁) (h₁ : ε₁ ≤ ε₀) : d.IsLevelMap ε₁ G := by
  have hsub : d.slab ε₁ ⊆ d.slab ε₀ := by
    rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
    exact ⟨u, ⟨⟨hu.1, hu.2.trans h₁⟩, Set.mem_univ _⟩, rfl⟩
  obtain ⟨U, hU, hsU, hGU⟩ := hG.smooth
  refine ⟨h₀, h₁.trans hG.le_width, ⟨U, hU, hsub.trans hsU, hGU⟩, fun x hx => hG.maps x (hsub hx),
    fun x hx => hG.level x (hsub hx), fun x hx => hG.equivariant x (hsub hx),
    hG.injective.mono hsub, fun x hx => hG.invertible x (hsub hx), ?_, hG.join, hG.near, hG.sigma,
    hG.source⟩
  intro c hc
  rw [← hG.onto c ⟨hc.1, hc.2.trans h₁⟩]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, hxc⟩
    exact ⟨hsub hx, hxc⟩
  · rintro ⟨⟨u, ⟨hu, -⟩, rfl⟩, hxc⟩
    have hbox : u ∈ d.box :=
      ⟨⟨by linarith [hu.1, hv.width], hu.2.trans hG.le_width⟩, Set.mem_univ _⟩
    have hm : d.mean (d.χ u) = u.1 := (hv.chart u hbox).2.2.2.1
    refine ⟨⟨u, ⟨⟨hu.1, ?_⟩, Set.mem_univ _⟩, rfl⟩, hxc⟩
    rw [← hm, hxc]; exact hc.2

theorem Valid.sigma_smooth {d : FlatCollar} (h : d.Valid) :
    ContDiffOn ℝ ∞ d.sigmaA d.V := by
  have he := h.frontier.band.equilibrium
  have hs : ContDiffOn ℝ ∞ (strengthSq d.B) d.V :=
    (contDiff_norm_sq ℝ).comp_contDiffOn he.field_smooth
  have hl : ContDiffOn ℝ ∞ (fun x => Real.log (strengthSq d.B x)) d.V :=
    hs.log fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr (he.nonzero x hx))
  exact (hl.fderiv_of_isOpen he.isOpen (by simp : ∞ + 1 ≤ ∞)).clm_apply
    h.frontier.translation.action.generator_smooth

theorem Valid.source_smooth {d : FlatCollar} (h : d.Valid) :
    ContDiffOn ℝ ∞ d.source d.V := by
  have him : MapsTo d.s d.V d.I := fun x hx =>
    h.frontier.band.label.image_eq ▸ Set.mem_image_of_mem d.s hx
  exact h.smooth_l.neg.div (h.speed.comp h.frontier.band.label.smooth him)
    fun x hx => (h.positive _ (him hx)).ne'

end FlatCollar

namespace FlatFrontierLevel

/-- Use the marking to project at fixed angles to the actual flux level and then propagate by the
true action. On a compact strip one Grönwall comparison in norm suffices, by interpolation.
The first jet at the join and compactness give a diffeomorphism on a shorter slab. -/
theorem exists_levelMap (hC : FlatFrontierEstimates) (d : FlatCollar)
    (hv : d.Valid) (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) :
    ∃ ε₀ : ℝ, ∃ G : E3 → E3, d.IsLevelMap ε₀ G := by
  obtain ⟨-, -, hψ, -, hσ, hh, hc, -⟩ := hC d hv hjet
  obtain ⟨a, P, G, hp⟩ := exists_param hv
  have hn := hp.near hv hψ
  obtain ⟨b, hb, hba, hi, hd, ho, hj⟩ := hp.diffeo hv hn
  refine ⟨b, G, hb, hba.le.trans hp.le, ⟨_, chi_open hv hp.le,
    Set.image_mono (strip_region hba), hp.smooth⟩, ?_, ?_, ?_, hi, hd, ho, hj, hn,
    displaced hv hc hn hv.sigma_smooth hσ, displaced hv hc hn hv.source_smooth hh⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hp.maps_level hv (strip_region hba hu)).1
  · rintro _ ⟨u, hu, rfl⟩
    have hr := strip_region hba hu
    exact (hp.maps_level hv hr).2.trans (hv.chart _ (region_box hp.le hr)).2.2.2.1.symm
  · rintro _ ⟨u, hu, rfl⟩
    exact hp.equivariant hv (strip_region hba hu)

end FlatFrontierLevel

end QS
