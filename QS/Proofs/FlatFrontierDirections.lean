module

public import QS.Proofs.FlatFrontierLevel
public import QS.Statements.IsodynamicJoinShear
import QS.Proofs.FlatFrontierLifting
import QS.Proofs.JointBoozerPhase
import Mathlib.Tactic.LinearCombination
import QS.Proofs.FlatFrontierEstimatesModes
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Module

/-! Components and exact phase for high and fixed modes.
* The family `d.X t u` has lifted angles `u ∈ ℝ²`; `Z` is the direction `k = (N, M)`
  (`HasAngularOrbit … 1`). An integer vector `k'` with `det(k', k) = 1` (`IsComplement`) fixes
  the angles `(θ, β)` dual to `(k', k)`: `u = θ k' + β k`, so `∂_θ` is the direction `k'`,
  `Z = ∂_β`.
* `K_r = ∂_θ + r Z` is the direction `k' + r k` (`slopeDir`). "`K_r f = 0` on the levels of `J`"
  is stated as invariance along that direction (`SlopeInvariant`), equivalent for smooth `f`.
* Levels are values `c` of the flux `Ψ`. `𝒪` (`active`) is the set of levels `c > 0` at which
  some derivative of `σ_a` (of order `≥ 0`) is nonzero at a point of `{Ψ = c}`; since all
  derivatives of `σ_a` along the surface of a function with zero transverse jet vanish, this
  means that some transverse derivative is not identically zero on `{Ψ = c}`.
* Functions of `(ψ, m)` are functions on the chart; `X = ∂_ψ` at fixed `m` (the field `flow` of
  `Valid`), and the meridional derivative `T` of a `φ`-independent function is
  `∂_m / ⟨∂_m χ, T⟩` (`chartT`), since `T ⊥ R = ∂_φ χ`.
* `𝔏`, `𝔈^k` on components (`BoundOn`, `ModeBoundOn`): the classes of `QS.Defs.FrontierErrors`
  with the points restricted to levels in a set, uniformly over a family of (set, function)
  pairs. The constants are independent of the component and of `r`. -/

@[expose] public section

namespace QS

namespace FlatCollar

open Set Complex
open scoped ContDiff

noncomputable section

/-- The direction `k = (N, M)` of `Z` in the lifted angles of the family. -/
def zDir (d : FlatCollar) : ℝ × ℝ := ((d.N : ℝ), (d.M : ℝ))

/-- The real vector of an integer vector. -/
def intVec (k : ℤ × ℤ) : ℝ × ℝ := ((k.1 : ℝ), (k.2 : ℝ))

/-- `det(k', k) = 1` for `k = (N, M)`. -/
def IsComplement (d : FlatCollar) (k' : ℤ × ℤ) : Prop := k'.1 * d.M - k'.2 * d.N = 1

/-- The direction of `K_r = ∂_θ + r Z`: `k' + r k`. -/
def slopeDir (d : FlatCollar) (k' : ℤ × ℤ) (r : ℝ) : ℝ × ℝ := intVec k' + r • d.zDir

/-- `𝒪`: the levels `c > 0` at which some derivative of `σ_a`, of order `≥ 0`, is nonzero at some
point of `{Ψ = c}`. -/
def active (d : FlatCollar) : Set ℝ :=
  {c | 0 < c ∧ ∃ x ∈ d.V, d.Ψ x = c ∧ ∃ j : ℕ, iteratedFDeriv ℝ j d.sigmaA x ≠ 0}

/-- `K_r f = 0` on the levels in `J`: `f` is invariant along `k' + r k` in the family angles. -/
def SlopeInvariant (d : FlatCollar) (J : Set ℝ) (k' : ℤ × ℤ) (r : ℝ) (f : E3 → ℝ) : Prop :=
  ∀ t ∈ d.I, ∀ u : ℝ × ℝ, d.Ψ (d.X t u) ∈ J → ∀ a : ℝ,
    f (d.X t (u + a • d.slopeDir k' r)) = f (d.X t u)

/-- A component of slope `r` inside the collar `(0, ε₀)`: a preconnected set of active levels on
which `K_r` kills `σ_a` and `h_a`. Each component admits a rational slope `r`. -/
structure IsSlopeComponent (d : FlatCollar) (ε₀ : ℝ) (k' : ℤ × ℤ) (J : Set ℝ) (r : ℝ) :
    Prop where
  sub : J ⊆ d.active ∩ Ioo 0 ε₀
  open' : IsOpen J
  preconnected : IsPreconnected J
  sigma : d.SlopeInvariant J k' r d.sigmaA
  source : d.SlopeInvariant J k' r d.source

/-- Lifts `θ_*, γ_*`: `θ ∘ G ∘ χ = θ_*(ψ, m)` and `β ∘ G ∘ χ = φ + γ_*(ψ, m)`, written
at `φ = 0` as `G(χ(ψ, m, 0)) = X_t(θ_* k' + γ_* k)` on the level `t = s(G(χ(ψ, m, 0)))`. -/
structure IsAngleLift (d : FlatCollar) (ε₀ : ℝ) (G : E3 → E3) (k' : ℤ × ℤ) (θ γ : ℝ × ℝ → ℝ) :
    Prop where
  smooth_θ : ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε₀ → ContDiffAt ℝ ∞ θ y
  smooth_γ : ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε₀ → ContDiffAt ℝ ∞ γ y
  lift : ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε₀ →
    G (d.χ (y.1, y.2, 0)) = d.X (d.s (G (d.χ (y.1, y.2, 0)))) (θ y • intVec k' + γ y • d.zDir)

/-- The exact phase `S_r = r θ_* - γ_*`. -/
def phase (θ γ : ℝ × ℝ → ℝ) (r : ℝ) (y : ℝ × ℝ) : ℝ := r * θ y - γ y

/-- `b_r = √(1 + r²)`. -/
def slopeNorm (r : ℝ) : ℝ := Real.sqrt (1 + r ^ 2)

/-- The meridian point `χ(ψ, m, 0)`. -/
def base (d : FlatCollar) (y : ℝ × ℝ) : E3 := d.χ (y.1, y.2, 0)

/-- `X = ∂_ψ` at fixed `m`, on functions of `(ψ, m)`. -/
def chartX {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ × ℝ → F)
    (y : ℝ × ℝ) : F :=
  deriv (fun z => g (z, y.2)) y.1

/-- The meridional derivative `T` on `φ`-independent functions of `(ψ, m)`:
`T g = ∂_m g / ⟨∂_m χ, T⟩`. -/
def chartT {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : FlatCollar)
    (g : ℝ × ℝ → F) (y : ℝ × ℝ) : F :=
  (inner ℝ (deriv (fun z => d.χ (y.1, z, 0)) y.2) (d.frame.T (d.base y)))⁻¹ •
    deriv (fun z => g (y.1, z)) y.2

/-- `ω` of the reference frame (`P = T + ω D`), on the meridian. -/
def omega (d : FlatCollar) (y : ℝ × ℝ) : ℝ := d.frame.pitch (d.base y)

/-- `Ĉ_r = T S_r - ω`. -/
def phaseCoeff (d : FlatCollar) (θ γ : ℝ × ℝ → ℝ) (r : ℝ) (y : ℝ × ℝ) : ℝ :=
  d.chartT (phase θ γ r) y - d.omega y

/-- `Ĵ_r = T(X S_r)`. -/
def phaseJ (d : FlatCollar) (θ γ : ℝ × ℝ → ℝ) (r : ℝ) (y : ℝ × ℝ) : ℝ :=
  d.chartT (chartX (phase θ γ r)) y

/-- `ĝ_r = c² (ρ⁻² + (T S_r)²)`, with `c² = ℓ²` (here `c = -ℓ`). -/
def phaseG (d : FlatCollar) (θ γ : ℝ × ℝ → ℝ) (r : ℝ) (y : ℝ × ℝ) : ℝ :=
  d.frame.ℓ (d.base y) ^ 2 * ((d.frame.ρ (d.base y)) ^ 2)⁻¹ +
    d.frame.ℓ (d.base y) ^ 2 * d.chartT (phase θ γ r) y ^ 2

/-- `p'` as a function of the level: `∂_ψ (p ∘ G ∘ χ)(ψ, m, 0)` (`p` is constant on `{Ψ = ψ}`). -/
def pPrime (d : FlatCollar) (G : E3 → E3) (y : ℝ × ℝ) : ℝ :=
  deriv (fun z => d.p (G (d.base (z, y.2)))) y.1

/-- `b = |∇ψ̄|/ρ` of the reference frame, on the meridian. -/
def bRef (d : FlatCollar) (y : ℝ × ℝ) : ℝ := d.frame.b (d.base y)

/-- `H = ρ T|B_*|² / (2 b²)`, as a function on space. -/
def Hcoef (d : FlatCollar) (x : E3) : ℝ :=
  d.frame.ρ x * fderiv ℝ (fun z => ‖d.frame.star z‖ ^ 2) x (d.frame.T x) / (2 * d.frame.b x ^ 2)

/-- `τ₀, q_B` of `IsodynamicJoinShear`: `Y = B/|B|² = τ₀ (∂_θ + q_B Z)` on every leaf of the collar. -/
def IsShearProfile (d : FlatCollar) (k' : ℤ × ℤ) (τ₀ q : ℝ → ℝ) : Prop :=
  ∀ t ∈ d.I, ∀ u : ℝ × ℝ, (strengthSq d.B (d.X t u))⁻¹ • d.B (d.X t u) =
    fderiv ℝ (d.X t) u (τ₀ t • (intVec k' + q t • d.zDir))

/-- `𝔏` (`k = 1`) or `𝔔` (`k = 2`) on the levels of a set, uniformly over a family. -/
def BoundOn (d : FlatCollar) (k : ℝ) (S : Set (Set ℝ × Signal)) : Prop :=
  (∃ η ∈ Ioc 0 d.ε, ∀ p ∈ S, ∀ y ∈ strip η, y.1 ∈ p.1 → ContDiffAt ℝ ∞ p.2 y) ∧
  ∀ (j : ℕ) (γ : ℝ), 0 < γ → γ < 1 → γ < k →
    ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Ioc 0 d.ε,
      ∀ τ ∈ Ioc 0 η, ∀ p ∈ S, ∀ y ∈ strip τ, y.1 ∈ p.1 → ∀ i ≤ j,
        ‖iteratedFDeriv ℝ i p.2 y‖ ≤ C * d.F τ ^ (k - γ)

/-- `𝔈^k` on the levels of a set, uniformly over a family, with arbitrary polynomial weights. -/
def ModeBoundOn (d : FlatCollar) (k : ℝ) (S : Set (Set ℝ × Modes)) : Prop :=
  (∃ η ∈ Ioc 0 d.ε, ∀ p ∈ S, ∀ n : ℤ, n ≠ 0 →
    ∀ y : ℝ × ℝ, y.1 ∈ p.1 ∩ Icc 0 η → ContDiffAt ℝ ∞ (p.2 n) y) ∧
  ∀ (a j : ℕ) (γ : ℝ), 0 < γ → γ < 1 → γ < k →
    ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Ioc 0 d.ε,
      ∀ τ ∈ Ioc 0 η, ∀ p ∈ S, ∀ n : ℤ, n ≠ 0 →
      ∀ y : ℝ × ℝ, y.1 ∈ p.1 ∩ Icc 0 τ → ∀ i ≤ j,
        |(n : ℝ)| ^ a * ‖iteratedFDeriv ℝ i (p.2 n) y‖ ≤ C * d.F τ ^ (k - γ)

end

theorem slopeNorm_one_le (r : ℝ) : 1 ≤ slopeNorm r := by
  unfold slopeNorm
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg r]

theorem slopeNorm_pos (r : ℝ) : 0 < slopeNorm r := zero_lt_one.trans_le (slopeNorm_one_le r)

theorem IsSlopeComponent.mem_strip {d : FlatCollar} {ε₀ : ℝ} {k' : ℤ × ℤ} {J : Set ℝ}
    {r ψ : ℝ} (h : d.IsSlopeComponent ε₀ k' J r) (hψ : ψ ∈ J) : ψ ∈ Icc 0 ε₀ :=
  ⟨(h.sub hψ).2.1.le, (h.sub hψ).2.2.le⟩

theorem IsAngleLift.phase_smooth {d : FlatCollar} {ε₀ : ℝ} {G : E3 → E3} {k' : ℤ × ℤ}
    {θ γ : ℝ × ℝ → ℝ} (h : d.IsAngleLift ε₀ G k' θ γ) (r : ℝ) {y : ℝ × ℝ}
    (hy : y.1 ∈ Icc 0 ε₀) : ContDiffAt ℝ ∞ (phase θ γ r) y :=
  (contDiffAt_const.mul (h.smooth_θ _ hy)).sub (h.smooth_γ _ hy)

theorem IsLevelMap.mode_smooth {d : FlatCollar} {ε₀ : ℝ} {G : E3 → E3} (h : d.IsLevelMap ε₀ G)
    (hv : d.Valid) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V)
    (n : ℤ) {y : ℝ × ℝ} (hy : y.1 ∈ Icc 0 ε₀) :
    ContDiffAt ℝ ∞ (modesOf (fun z => (f (G (d.χ z)) : ℂ)) n) y := by
  obtain ⟨U, hU, hsub, hs⟩ := h.smooth
  refine modes_smooth (η := ε₀) ?_ n y hy
  intro z hz
  have hχ : d.χ z ∈ d.slab ε₀ := ⟨z, hz, rfl⟩
  have hz' : z ∈ d.box := ⟨⟨by linarith [hz.1.1, hv.width], hz.1.2.trans h.le_width⟩, trivial⟩
  have hfg := hf.contDiffAt (hv.frontier.band.label.isOpen.mem_nhds (h.maps _ hχ))
  have hg := hs.contDiffAt (hU.mem_nhds (hsub hχ))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    (hfg.comp z (hg.comp z (hv.chart z hz').1))

end FlatCollar

namespace FlatFrontierComponents

open Set Complex FlatCollar
open scoped ContDiff

private theorem weight_eq (n : ℤ) (x : ℝ) :
    (fourier (-n) (x : AddCircle (2 * Real.pi - 0)) : ℂ) =
      exp (-(Complex.I * n * (x : ℂ))) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- Translation of an arbitrary periodic signal over a full period. -/
theorem shiftedCoeff {f : ℝ → ℂ} (hp : Function.Periodic f (2 * Real.pi)) (n : ℤ) (a : ℝ) :
    fourierCoeffOn Real.two_pi_pos (fun x => f (x + a)) n =
    exp (Complex.I * n * (a : ℂ)) * fourierCoeffOn Real.two_pi_pos f n := by
  let g (x : ℝ) := exp (-(Complex.I * n * (x : ℂ))) * f x
  have hg : Function.Periodic g (2 * Real.pi) := by
    intro x
    dsimp [g]
    rw [hp x, ofReal_add, ofReal_mul, ofReal_ofNat]
    rw [show -(Complex.I * n * ((x : ℂ) + 2 * Real.pi)) =
      -(Complex.I * n * x) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hi : (∫ x in (0 : ℝ)..(2 * Real.pi), g (x + a)) = ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm _ a, hg.intervalIntegral_add_eq a 0,
      zero_add]
  have hfn : (fun x : ℝ => exp (-(Complex.I * n * (x : ℂ))) * f (x + a)) =
      fun x : ℝ => exp (Complex.I * n * (a : ℂ)) * g (x + a) := by
    funext x
    dsimp [g]
    rw [← mul_assoc, ← exp_add, ofReal_add]
    congr 2
    ring
  simp only [fourierCoeffOn_eq_integral, smul_eq_mul, weight_eq, hfn]
  rw [intervalIntegral.integral_const_mul, hi, mul_smul_comm]

section Levels

variable {d : FlatCollar} (hv : d.Valid) {ε₀ : ℝ} {G : E3 → E3}
  (hG : d.IsLevelMap ε₀ G) {ψ t : ℝ}

include hv

theorem mem_label {x : E3} (hx : x ∈ d.V) : d.s x ∈ d.I :=
  hv.frontier.band.label.image_eq ▸ Set.mem_image_of_mem d.s hx

theorem label_eq {x y : E3} (hx : x ∈ d.V) (hy : y ∈ d.V) (he : d.Ψ x = d.Ψ y) :
    d.s x = d.s y := by
  obtain ⟨p, -, hp, hΨ⟩ := hv.radial
  have hI := hv.frontier.band.label
  have hmono : StrictMonoOn p d.I := by
    refine strictMonoOn_of_deriv_pos (convex_iff_ordConnected.2 hI.interval_connected)
      (fun z hz => (hp z hz).continuousAt.continuousWithinAt) ?_
    intro z hz
    rw [hI.interval_open.interior_eq] at hz
    rw [(hp z hz).deriv]
    exact hv.positive z hz
  rw [hΨ x hx, hΨ y hy] at he
  exact hmono.injOn (mem_label hv hx) (mem_label hv hy) he

theorem flux_const (ht : t ∈ d.I) (u v : ℝ × ℝ) :
    d.Ψ (d.X t u) = d.Ψ (d.X t v) := by
  have hin : ∀ a, d.X t a ∈ leaf d.V d.s t := fun a =>
    (hv.frontier.translation.family.chart t ht).range_eq ▸ Set.mem_range_self a
  obtain ⟨p, -, -, hΨ⟩ := hv.radial
  rw [hΨ _ (hin u).1, hΨ _ (hin v).1, (hin u).2, (hin v).2]

theorem orbit (ht : t ∈ d.I) (u : ℝ × ℝ) (φ : ℝ) :
    d.Φ φ (d.X t u) = d.X t (u + φ • d.zDir) := by
  simpa only [one_smul, zDir] using (hv.frontier.translation.orbit t ht u).2 φ

theorem period_shift (ht : t ∈ d.I) (u : ℝ × ℝ) (a : ℤ × ℤ) :
    d.X t (u + (2 * Real.pi) • intVec a) = d.X t u := by
  apply ((hv.frontier.translation.family.chart t ht).fibers _ _).mpr
  exact ⟨⟨a.1, by simp [intVec, mul_comm]⟩, ⟨a.2, by simp [intVec, mul_comm]⟩⟩

theorem periodic_orbit (ht : t ∈ d.I) (u : ℝ × ℝ) (f : E3 → ℝ) :
    Function.Periodic (fun φ => (f (d.X t (u + φ • d.zDir)) : ℂ)) (2 * Real.pi) := by
  intro φ
  dsimp only
  rw [add_smul, ← add_assoc]
  exact congrArg (fun x => (f x : ℂ)) (period_shift hv ht (u + φ • d.zDir) (d.N, d.M))

include hG

theorem level_at (hψ : ψ ∈ Icc 0 ε₀) (m : ℝ) :
    G (d.base (ψ, m)) ∈ d.V ∧ d.Ψ (G (d.base (ψ, m))) = ψ ∧
    ∀ φ : ℝ, G (d.χ (ψ, m, φ)) = d.Φ φ (G (d.base (ψ, m))) := by
  have hp : ψ ∈ Icc (-d.ε) d.ε :=
    ⟨by linarith [hv.width, hψ.1], hψ.2.trans hG.le_width⟩
  have hb : d.base (ψ, m) ∈ d.slab ε₀ :=
    ⟨(ψ, m, 0), ⟨hψ, trivial⟩, rfl⟩
  refine ⟨hG.maps _ hb, (hG.level _ hb).trans (hv.chart (ψ, m, 0) ⟨hp, trivial⟩).2.2.2.1, ?_⟩
  intro φ
  rw [hv.rotation ψ hp m φ]
  exact hG.equivariant _ hb φ

theorem mode_at (hψ : ψ ∈ Icc 0 ε₀) (m : ℝ) (ht : t ∈ d.I) (u : ℝ × ℝ)
    (hu : G (d.base (ψ, m)) = d.X t u) (f : E3 → ℝ) (n : ℤ) :
    modesOf (fun y => (f (G (d.χ y)) : ℂ)) n (ψ, m) =
      fourierCoeffOn Real.two_pi_pos (fun φ => (f (d.X t (u + φ • d.zDir)) : ℂ)) n := by
  simp only [modesOf, (level_at hv hG hψ m).2.2, hu, orbit hv ht]

end Levels

/-- **Support.** If `f` is `K_r`-invariant on the levels of `J` and `n r ∉ ℤ`, the `n`-th
mode of `f ∘ G` vanishes at those levels. Applied to `σ_a` and `h_a` it gives `σ_n = h_n = 0`. -/
theorem support {d : FlatCollar} (hv : d.Valid) {ε₀ : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε₀ G)
    {k' : ℤ × ℤ} (_hk' : d.IsComplement k') {J : Set ℝ} {r : ℝ} {f : E3 → ℝ}
    (_hc : ContinuousOn f d.V) (hf : d.SlopeInvariant J k' r f) {n : ℤ} (hn : ∀ z : ℤ, (n : ℝ) * r ≠ z) {y : ℝ × ℝ}
    (hy : y.1 ∈ J ∩ Icc 0 ε₀) :
    modesOf (fun y => (f (G (d.χ y)) : ℂ)) n y = 0 := by
  obtain ⟨ψ, m⟩ := y
  obtain ⟨hx, hxψ, -⟩ := level_at hv hG (ψ := ψ) hy.2 m
  have ht := mem_label hv hx
  let t := d.s (G (d.base (ψ, m)))
  have ht' : G (d.base (ψ, m)) ∈ Set.range (d.X t) := by
    rw [(hv.frontier.translation.family.chart t ht).range_eq]
    exact ⟨hx, rfl⟩
  obtain ⟨u, hu⟩ := ht'
  rw [mode_at hv hG hy.2 m ht u hu.symm f n]
  let g (φ : ℝ) : ℂ := f (d.X t (u + φ • d.zDir))
  let a := (2 * Real.pi) * r
  have hshift : (fun φ => g (φ + a)) = g := by
    funext φ
    have huJ : d.Ψ (d.X t (u + φ • d.zDir)) ∈ J := by
      rw [flux_const hv ht _ u, hu, hxψ]
      exact hy.1
    have he := hf t ht _ huJ (2 * Real.pi)
    rw [show (u + φ • d.zDir) + (2 * Real.pi) • d.slopeDir k' r =
        u + (φ + a) • d.zDir + (2 * Real.pi) • intVec k' by unfold a slopeDir; module,
      period_shift hv ht] at he
    exact congrArg Complex.ofReal he
  have he := shiftedCoeff (periodic_orbit hv ht u f) n a
  change fourierCoeffOn _ (fun φ => g (φ + a)) n = exp _ * fourierCoeffOn _ g n at he
  rw [hshift] at he
  have hne : exp (Complex.I * n * (a : ℂ)) ≠ 1 := by
    intro heq
    obtain ⟨z, hz⟩ := exp_eq_one_iff.mp heq
    apply hn z
    apply ofReal_injective
    apply mul_right_cancel₀ (show (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    unfold a at hz
    push_cast at hz ⊢
    rw [← hz]
    ring
  exact (mul_left_eq_self₀.mp he.symm).resolve_left hne

/-- A primitive direction extends to a positively oriented integral basis. -/
theorem exists_complement {d : FlatCollar} (hv : d.Valid) :
    ∃ k' : ℤ × ℤ, d.IsComplement k' := by
  obtain ⟨a, b, hab⟩ := JointBoozer.isCoprime_of_coprime hv.frontier.translation.coprime
  refine ⟨(a, -b), ?_⟩
  simpa [IsComplement] using hab

/-- The angle lifts exist (`G_* D = Z`, and the family angles are a covering). -/
theorem exists_angleLift {d : FlatCollar} (hv : d.Valid) {ε₀ : ℝ} {G : E3 → E3}
    (hG : d.IsLevelMap ε₀ G) {k' : ℤ × ℤ} (hk' : d.IsComplement k') :
    ∃ θ γ : ℝ × ℝ → ℝ, d.IsAngleLift ε₀ G k' θ γ := by
  obtain ⟨U, hU, hsub, hs⟩ := hG.smooth
  have hx (y : ℝ × ℝ) (hy : y.1 ∈ Icc 0 ε₀) :
      ContDiffAt ℝ ∞ (fun z => G (d.base z)) y ∧ G (d.base y) ∈ d.V := by
    have hm : d.base y ∈ d.slab ε₀ := ⟨(y.1, y.2, 0), ⟨hy, trivial⟩, rfl⟩
    have hb : (y.1, y.2, 0) ∈ d.box :=
      ⟨⟨by linarith [hv.width, hy.1], hy.2.trans hG.le_width⟩, trivial⟩
    have hc : ContDiffAt ℝ ∞ d.base y :=
      (hv.chart _ hb).1.comp y (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
    exact ⟨(hs.contDiffAt (hU.mem_nhds (hsub hm))).comp y hc, hG.maps _ hm⟩
  obtain ⟨u, hu⟩ := FlatFrontierLifting.lift_marking hv hG.width.le hx
  let θ (y : ℝ × ℝ) := d.M * (u y).1 - d.N * (u y).2
  let γ (y : ℝ × ℝ) := k'.1 * (u y).2 - k'.2 * (u y).1
  refine ⟨θ, γ, ?_, ?_, ?_⟩
  · intro y hy
    exact (contDiffAt_const.mul (hu y hy).1.fst).sub (contDiffAt_const.mul (hu y hy).1.snd)
  · intro y hy
    exact (contDiffAt_const.mul (hu y hy).1.snd).sub (contDiffAt_const.mul (hu y hy).1.fst)
  · intro y hy
    have hdet : (k'.1 : ℝ) * d.M - k'.2 * d.N = 1 := by
      unfold IsComplement at hk'
      exact_mod_cast hk'
    have hvec : θ y • intVec k' + γ y • d.zDir = u y := by
      ext <;> simp only [θ, γ, intVec, zDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      · linear_combination (u y).1 * hdet
      · linear_combination (u y).2 * hdet
    rw [hvec]
    exact (hu y hy).2.symm

/-- **Exact phase.** If `f` is `K_r`-invariant on the levels of `J`, then on
those levels `(f∘G)_n(ψ, m) = e^{-in(S_r(ψ,m) - S_r(ψ,m₀))} (f∘G)_n(ψ, m₀)`. Applied to `σ_a`
and `h_a`. No condition on `n r` is needed with lifted `m`. -/
theorem phase_mode {d : FlatCollar} (hv : d.Valid) {ε₀ : ℝ} {G : E3 → E3}
    (hG : d.IsLevelMap ε₀ G) {k' : ℤ × ℤ} (_hk' : d.IsComplement k') {θ γ : ℝ × ℝ → ℝ}
    (hθ : d.IsAngleLift ε₀ G k' θ γ) {J : Set ℝ} {r : ℝ} {f : E3 → ℝ}
    (_hc : ContinuousOn f d.V) (hf : d.SlopeInvariant J k' r f) (n : ℤ) {ψ : ℝ} (hψ : ψ ∈ J ∩ Icc 0 ε₀) (m m₀ : ℝ) :
    modesOf (fun y => (f (G (d.χ y)) : ℂ)) n (ψ, m) =
      exp (-(Complex.I * n * (phase θ γ r (ψ, m) - phase θ γ r (ψ, m₀)))) *
        modesOf (fun y => (f (G (d.χ y)) : ℂ)) n (ψ, m₀) := by
  let u (b : ℝ) := θ (ψ, b) • intVec k' + γ (ψ, b) • d.zDir
  let x (b : ℝ) := G (d.base (ψ, b))
  have hx (b : ℝ) : x b ∈ d.V := (level_at hv hG hψ.2 b).1
  have hΨ (b : ℝ) : d.Ψ (x b) = ψ := (level_at hv hG hψ.2 b).2.1
  let t := d.s (x m₀)
  have ht : t ∈ d.I := mem_label hv (hx m₀)
  have hu (b : ℝ) : x b = d.X t (u b) := by
    have hl : x b = d.X (d.s (x b)) (u b) := hθ.lift (ψ, b) hψ.2
    rwa [label_eq hv (hx b) (hx m₀) ((hΨ b).trans (hΨ m₀).symm)] at hl
  rw [mode_at hv hG hψ.2 m ht _ (hu m), mode_at hv hG hψ.2 m₀ ht _ (hu m₀)]
  let a := -(phase θ γ r (ψ, m) - phase θ γ r (ψ, m₀))
  let g (φ : ℝ) : ℂ := f (d.X t (u m₀ + φ • d.zDir))
  have hshift : (fun φ => (f (d.X t (u m + φ • d.zDir)) : ℂ)) = fun φ => g (φ + a) := by
    funext φ
    have huJ : d.Ψ (d.X t (u m₀ + (φ + a) • d.zDir)) ∈ J := by
      rw [flux_const hv ht _ (u m₀), ← hu m₀, hΨ]
      exact hψ.1
    have he := hf t ht _ huJ (θ (ψ, m) - θ (ψ, m₀))
    rw [show u m₀ + (φ + a) • d.zDir + (θ (ψ, m) - θ (ψ, m₀)) • d.slopeDir k' r =
        u m + φ • d.zDir by unfold a u phase slopeDir; module] at he
    exact congrArg Complex.ofReal he
  rw [hshift, shiftedCoeff (f := g) (periodic_orbit hv ht (u m₀) f)]
  simp only [a, ofReal_neg, ofReal_sub, mul_neg, g]

end FlatFrontierComponents

end QS
