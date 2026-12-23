module

public import QS.Proofs.DefiniteDiskRaw
import QS.Proofs.DefiniteDiskScale
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Algebra.Order.ToIntervalMod

/-! Levels of a raw disk (statements/DefiniteBoozerDisk.md, complete small leaves).

* `restrict`: a raw disk stays a raw disk, with its core data, on a smaller flux interval.
* `level_eq`: a function `f` on the disk with `df = w(ψ) dψ` is `G(ψ)` with
  `G(h) = f(0, √(2h), 0)`: it is constant in `l` and under rotations of `z`.
* `strictMonoOn_level`: if `ε w > 0` then `ε G` is strictly increasing on `[0, δ)`.
* `isOpen_image`: the position map is a local diffeomorphism (`S > 0`), so its image is open.
* `eventually_mem`: points with small `ψ` lie in any given open neighbourhood of the axis.
* `isCompact_level`: the image of a level `ψ = h` is compact. -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk
open scoped ContDiff Topology

/-! ### Smaller flux intervals -/

/-- The same disk on the smaller flux interval `[0, δ')`. -/
def withFlux (d : BoozerDisk) (δ' : ℝ) : BoozerDisk := { d with δ := δ' }

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {ε κ δ' : ℝ} {d : BoozerDisk}

theorem disk_withFlux_subset (hδ : δ' ≤ d.δ) : (withFlux d δ').disk ⊆ d.disk :=
  fun _ hz => lt_of_lt_of_le hz hδ

theorem domain_withFlux_subset (hδ : δ' ≤ d.δ) : (withFlux d δ').domain ⊆ d.domain :=
  fun _ hy => ⟨trivial, disk_withFlux_subset hδ hy.2⟩

theorem fluxes_withFlux_subset (hδ : δ' ≤ d.δ) : (withFlux d δ').fluxes ⊆ d.fluxes :=
  fun _ hh => ⟨hh.1, lt_of_lt_of_le hh.2 hδ⟩

theorem isRawDisk_withFlux (h : IsRawDisk U B p κ d) (hδ0 : 0 < δ') (hδ : δ' ≤ d.δ) :
    IsRawDisk U B p κ (withFlux d δ') where
  flux_pos := hδ0
  g_pos := h.g_pos
  smooth := h.smooth.mono (domain_withFlux_subset hδ)
  image := (Set.image_mono (domain_withFlux_subset hδ)).trans h.image
  fibers y hy y' hy' := h.fibers y (domain_withFlux_subset hδ hy) y' (domain_withFlux_subset hδ hy')
  positive y hy := h.positive y (domain_withFlux_subset hδ hy)
  closed_axis := h.closed_axis
  smooth_axis := h.smooth_axis
  unit_speed := h.unit_speed
  curvature_pos := h.curvature_pos
  smooth_strength := h.smooth_strength.mono (disk_withFlux_subset hδ)
  strength_pos z hz := h.strength_pos z (disk_withFlux_subset hδ hz)
  linear_strength := h.linear_strength
  smooth_radial := h.smooth_radial.mono (domain_withFlux_subset hδ)
  periodic z hz := h.periodic z (disk_withFlux_subset hδ hz)
  smooth_G := h.smooth_G.mono (fluxes_withFlux_subset hδ)
  smooth_I := h.smooth_I.mono (fluxes_withFlux_subset hδ)
  smooth_J := h.smooth_J.mono (fluxes_withFlux_subset hδ)
  smooth_speed := h.smooth_speed.mono (fluxes_withFlux_subset hδ)
  smooth_pressure := h.smooth_pressure.mono (fluxes_withFlux_subset hδ)
  angular_factor hh hm := h.angular_factor hh (fluxes_withFlux_subset hδ hm)
  transverse hh hm := h.transverse hh (fluxes_withFlux_subset hδ hm)
  strength y hy := h.strength y (domain_withFlux_subset hδ hy)
  pressure y hy := h.pressure y (domain_withFlux_subset hδ hy)
  contravariant y hy := h.contravariant y (domain_withFlux_subset hδ hy)
  jacobian y hy := h.jacobian y (domain_withFlux_subset hδ hy)
  longitudinal y hy := h.longitudinal y (domain_withFlux_subset hδ hy)
  covariant_u y hy := h.covariant_u y (domain_withFlux_subset hδ hy)
  covariant_v y hy := h.covariant_v y (domain_withFlux_subset hδ hy)

theorem rawCore_withFlux (h : RawCore Γ Φ K Ψ ε d) (hδ : δ' ≤ d.δ) :
    RawCore Γ Φ K Ψ ε (withFlux d δ') where
  core := h.core
  action z hz := h.action z (disk_withFlux_subset hδ hz)
  generator y hy := h.generator y (domain_withFlux_subset hδ hy)
  primitive y hy := h.primitive y (domain_withFlux_subset hδ hy)
  sign hh hm := h.sign hh (fluxes_withFlux_subset hδ hm)

/-! ### Functions of the flux -/

/-- Rotation of the transverse pair by the angle `θ`. -/
noncomputable def rot (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * z.1 - Real.sin θ * z.2, Real.sin θ * z.1 + Real.cos θ * z.2)

theorem psi_rot (θ : ℝ) (z : ℝ × ℝ) : ψ (rot θ z) = ψ z := by
  simp only [ψ, q, rot]
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination (z.1 ^ 2 + z.2 ^ 2) / 2 * h

theorem hasDerivAt_rot (z : ℝ × ℝ) (θ : ℝ) :
    HasDerivAt (fun θ => rot θ z) (-(rot θ z).2, (rot θ z).1) θ := by
  have h1 : HasDerivAt (fun θ => Real.cos θ * z.1 - Real.sin θ * z.2)
      (-Real.sin θ * z.1 - Real.cos θ * z.2) θ :=
    ((Real.hasDerivAt_cos θ).mul_const z.1).sub ((Real.hasDerivAt_sin θ).mul_const z.2)
  have h2 : HasDerivAt (fun θ => Real.sin θ * z.1 + Real.cos θ * z.2)
      (Real.cos θ * z.1 + -Real.sin θ * z.2) θ :=
    ((Real.hasDerivAt_sin θ).mul_const z.1).add ((Real.hasDerivAt_cos θ).mul_const z.2)
  have e : ((-(rot θ z).2, (rot θ z).1) : ℝ × ℝ) =
      (-Real.sin θ * z.1 - Real.cos θ * z.2, Real.cos θ * z.1 + -Real.sin θ * z.2) := by
    simp only [rot, Prod.mk.injEq]
    constructor <;> ring
  rw [e]
  exact h1.prodMk h2

/-- Every pair is a rotation of the point `(√(2ψ), 0)`. -/
theorem exists_rot (z : ℝ × ℝ) : ∃ θ : ℝ, rot θ z = (Real.sqrt (2 * ψ z), 0) := by
  have h2 : 2 * ψ z = z.1 ^ 2 + z.2 ^ 2 := by simp only [ψ, q]; ring
  by_cases hz : z = 0
  · refine ⟨0, ?_⟩
    subst hz
    simp [rot, ψ, q]
  set c : ℂ := ⟨z.1, z.2⟩ with hc
  have hc0 : c ≠ 0 := by
    intro h0
    apply hz
    have h1 : z.1 = 0 := congrArg Complex.re h0
    have h2' : z.2 = 0 := congrArg Complex.im h0
    exact Prod.ext h1 h2'
  have hn : ‖c‖ = Real.sqrt (2 * ψ z) := by
    rw [Complex.norm_def, Complex.normSq_mk, h2]
    ring_nf
  have hnpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hsq : ‖c‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have hre : c.re = z.1 := rfl
  have him : c.im = z.2 := rfl
  have hn0 : ‖c‖ ≠ 0 := hnpos.ne'
  refine ⟨-Complex.arg c, ?_⟩
  simp only [rot, Real.cos_neg, Real.sin_neg, Complex.cos_arg hc0, Complex.sin_arg, hre, him]
  rw [← hn]
  refine Prod.ext ?_ ?_
  · dsimp only
    field_simp
    linear_combination -hsq
  · dsimp only
    field_simp
    ring

variable {f : ℝ × ℝ × ℝ → ℝ}

/-- Hypotheses on `f` in `level_eq`: differentiable with `df = w(ψ) (u du + v dv)`. -/
structure IsFluxFunction (d : BoozerDisk) (f : ℝ × ℝ × ℝ → ℝ) : Prop where
  differentiable : ∀ y ∈ d.domain, DifferentiableAt ℝ f y
  fderiv_eq : ∀ y ∈ d.domain, ∀ v : ℝ × ℝ × ℝ,
    fderiv ℝ f y v = d.w (ψ y.2) * (y.2.1 * v.2.1 + y.2.2 * v.2.2)

theorem level_l (hf : IsFluxFunction d f) {z : ℝ × ℝ} (hz : z ∈ d.disk) (l : ℝ) :
    f (l, z) = f (0, z) := by
  have hmem : ∀ τ : ℝ, ((τ, z) : ℝ × ℝ × ℝ) ∈ d.domain := fun τ => ⟨trivial, hz⟩
  have hder : ∀ τ : ℝ, HasDerivAt (fun τ => f (τ, z)) 0 τ := by
    intro τ
    have hc : HasDerivAt (fun t : ℝ => ((t, z) : ℝ × ℝ × ℝ)) ((1, 0) : ℝ × ℝ × ℝ) τ :=
      (hasDerivAt_id' τ).prodMk (hasDerivAt_const τ z)
    have h1 := (hf.differentiable _ (hmem τ)).hasFDerivAt.comp_hasDerivAt τ hc
    rw [hf.fderiv_eq _ (hmem τ)] at h1
    exact h1.congr_deriv (by simp)
  exact is_const_of_deriv_eq_zero (fun τ => (hder τ).differentiableAt) (fun τ => (hder τ).deriv) l 0

theorem level_rot (hf : IsFluxFunction d f) {z : ℝ × ℝ} (hz : z ∈ d.disk) (θ : ℝ) :
    f (0, rot θ z) = f (0, z) := by
  have hmem : ∀ τ : ℝ, ((0 : ℝ), rot τ z) ∈ d.domain := fun τ =>
    ⟨trivial, show ψ (rot τ z) < d.δ by rw [psi_rot]; exact hz⟩
  have hder : ∀ τ : ℝ, HasDerivAt (fun τ => f (0, rot τ z)) 0 τ := by
    intro τ
    have hc : HasDerivAt (fun t : ℝ => ((0 : ℝ), rot t z))
        ((0 : ℝ), (-(rot τ z).2, (rot τ z).1)) τ :=
      (hasDerivAt_const τ (0 : ℝ)).prodMk (hasDerivAt_rot z τ)
    have h1 := (hf.differentiable _ (hmem τ)).hasFDerivAt.comp_hasDerivAt τ hc
    rw [hf.fderiv_eq _ (hmem τ)] at h1
    exact h1.congr_deriv (by dsimp only; ring)
  have h0 : rot 0 z = z := by simp [rot]
  have := is_const_of_deriv_eq_zero (fun τ => (hder τ).differentiableAt)
    (fun τ => (hder τ).deriv) θ 0
  simpa [h0] using this

/-- The value of a flux function on the level `h`. -/
noncomputable def levelValue (f : ℝ × ℝ × ℝ → ℝ) (h : ℝ) : ℝ :=
  f (0, (Real.sqrt (2 * h), 0))

/-- **A flux function depends only on the flux.** -/
theorem level_eq (hf : IsFluxFunction d f) {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) :
    f y = levelValue f (ψ y.2) := by
  obtain ⟨θ, hθ⟩ := exists_rot y.2
  have h1 := level_l hf hy.2 y.1
  have h2 := level_rot hf hy.2 θ
  rw [hθ] at h2
  rw [levelValue, h2, ← h1]

theorem sqrt_mem_disk {h : ℝ} (hh : h ∈ d.fluxes) :
    ((Real.sqrt (2 * h), (0 : ℝ)) : ℝ × ℝ) ∈ d.disk := by
  show ψ (Real.sqrt (2 * h), (0 : ℝ)) < d.δ
  simp only [ψ, q]
  rw [Real.sq_sqrt (by linarith [hh.1])]
  linarith [hh.2]

theorem psi_sqrt {h : ℝ} (hh : 0 ≤ h) : ψ ((Real.sqrt (2 * h), (0 : ℝ)) : ℝ × ℝ) = h := by
  simp only [ψ, q]
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- **The flux function is strictly monotone in the flux,** in the direction of `ε`. -/
theorem strictMonoOn_level (hf : IsFluxFunction d f) (hsign : ∀ h ∈ d.fluxes, 0 < ε * d.w h) :
    StrictMonoOn (fun h => ε * levelValue f h) d.fluxes := by
  set R := Real.sqrt (2 * d.δ) with hR
  set k : ℝ → ℝ := fun ρ => ε * f (0, (ρ, 0)) with hk
  have hmemρ : ∀ ρ ∈ Set.Ico 0 R, ((0 : ℝ), ((ρ, 0) : ℝ × ℝ)) ∈ d.domain := by
    intro ρ hρ
    refine ⟨trivial, ?_⟩
    show ψ ((ρ, 0) : ℝ × ℝ) < d.δ
    have hρ2 : ρ ^ 2 < 2 * d.δ := by
      have h0 : 0 ≤ 2 * d.δ := by
        have := lt_of_le_of_lt hρ.1 hρ.2
        rw [hR] at this
        exact (Real.sqrt_pos.1 this).le
      calc ρ ^ 2 < R ^ 2 := by
            exact pow_lt_pow_left₀ hρ.2 hρ.1 (by norm_num)
        _ = 2 * d.δ := Real.sq_sqrt h0
    simp only [ψ, q]
    linarith
  have hder : ∀ ρ ∈ Set.Ico 0 R,
      HasDerivAt k (ε * (d.w (ψ ((ρ, 0) : ℝ × ℝ)) * ρ)) ρ := by
    intro ρ hρ
    have hc : HasDerivAt (fun t : ℝ => ((0 : ℝ), ((t, 0) : ℝ × ℝ))) ((0 : ℝ), ((1, 0) : ℝ × ℝ)) ρ :=
      (hasDerivAt_const ρ (0 : ℝ)).prodMk ((hasDerivAt_id' ρ).prodMk (hasDerivAt_const ρ 0))
    have h1 := (hf.differentiable _ (hmemρ ρ hρ)).hasFDerivAt.comp_hasDerivAt ρ hc
    rw [hf.fderiv_eq _ (hmemρ ρ hρ)] at h1
    have h2 := h1.const_mul ε
    exact h2.congr_deriv (by dsimp only; ring)
  have hmono : StrictMonoOn k (Set.Ico 0 R) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 R) ?_ ?_
    · intro ρ hρ
      exact (hder ρ hρ).continuousAt.continuousWithinAt
    · intro ρ hρ
      rw [interior_Ico] at hρ
      rw [(hder ρ (Set.Ioo_subset_Ico_self hρ)).deriv]
      have hfl : ψ ((ρ, 0) : ℝ × ℝ) ∈ d.fluxes := by
        refine ⟨?_, (hmemρ ρ (Set.Ioo_subset_Ico_self hρ)).2⟩
        simp only [ψ, q]
        positivity
      have := hsign _ hfl
      have := mul_pos this hρ.1
      linarith [this]
  intro h₁ hh₁ h₂ hh₂ hlt
  have hs : ∀ h ∈ d.fluxes, Real.sqrt (2 * h) ∈ Set.Ico 0 R := by
    intro h hh
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt (by linarith [hh.1]) (by linarith [hh.2])⟩
  exact hmono (hs h₁ hh₁) (hs h₂ hh₂) (Real.sqrt_lt_sqrt (by linarith [hh₁.1]) (by linarith))

theorem injOn_level (hf : IsFluxFunction d f) (hsign : ∀ h ∈ d.fluxes, 0 < ε * d.w h) :
    Set.InjOn (levelValue f) d.fluxes := by
  intro h₁ hh₁ h₂ hh₂ heq
  exact (strictMonoOn_level hf hsign).injOn hh₁ hh₂ (by simp only [heq])

end QS.DefiniteDisk
