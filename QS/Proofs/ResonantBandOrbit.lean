module

public import QS.Proofs.ResonantBandFrenet
import QS.Proofs.ResonantBandPairing
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.FieldSimp

/-! The closed field line through a point of a band of zero phase speed in `ResonantAzimuthal`.

With `A ≡ c ≠ 0` on `D`, `K = (c/F) B = c |B|⁻¹ T` on the band over `D`, and `|B|` is constant
on each orbit. For `μ = |B(x₀)|/c` the curve `γ(u) = Φ(μu) x₀` has `γ' = T ∘ γ`, stays in the
band and has period `P = 2π/|μ|`, where the action time is `±2π`. -/

public section

namespace QS.ResonantBand

open Filter Topology InnerProductSpace Set
open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

theorem orbit_mem (hact : IsRegularAngularAction V B s I Φ K Ψ A a) {D : Set ℝ} {x0 : E3}
    (hx0 : x0 ∈ V) (hx0D : s x0 ∈ D) (v : ℝ) : Φ v x0 ∈ {z | z ∈ V ∧ s z ∈ D} :=
  ⟨hact.action.image_eq v ▸ mem_image_of_mem _ hx0, by
    rw [hact.label_invariant x0 hx0 v]; exact hx0D⟩

theorem norm_field_orbit (hact : IsRegularAngularAction V B s I Φ K Ψ A a) {x0 : E3}
    (hx0 : x0 ∈ V) (v : ℝ) : ‖B (Φ v x0)‖ = ‖B x0‖ := by
  have h1 := hact.strength_invariant x0 hx0 v
  rw [strengthSq_apply, strengthSq_apply] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- `K = (c/F) B` on the band over `D`. -/
theorem generator_eq (hband : IsRegularBand V B p s I)
    (hact : IsRegularAngularAction V B s I Φ K Ψ A a) {D : Set ℝ} (hzero : ∀ t ∈ D, a t = 0)
    {c : ℝ} (hAc : ∀ t ∈ D, A t = c) {y : E3} (hy : y ∈ V) (hyD : s y ∈ D) :
    K y = (c / strengthSq B y) • B y := by
  have hF0 : strengthSq B y ≠ 0 := by
    rw [strengthSq_apply]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hband.equilibrium.nonzero y hy))
  have h1 := strength_smul_generator hact hy (hzero _ hyD)
  rw [hAc _ hyD] at h1
  rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hF0, one_smul]

/-- The field line `γ(u) = Φ(μu) x₀`, `μ = |B(x₀)|/c`, has unit tangent `T`. -/
theorem orbit_hasDerivAt (hband : IsRegularBand V B p s I)
    (hact : IsRegularAngularAction V B s I Φ K Ψ A a) {D : Set ℝ} (hzero : ∀ t ∈ D, a t = 0)
    {c : ℝ} (hc : c ≠ 0) (hAc : ∀ t ∈ D, A t = c) {x0 : E3} (hx0 : x0 ∈ V) (hx0D : s x0 ∈ D)
    (u : ℝ) :
    HasDerivAt (fun u => Φ (‖B x0‖ / c * u) x0) (unitField B (Φ (‖B x0‖ / c * u) x0)) u := by
  have hm0 : ‖B x0‖ ≠ 0 := norm_ne_zero_iff.mpr (hband.equilibrium.nonzero x0 hx0)
  have h1 : HasDerivAt (fun u => Φ (‖B x0‖ / c * u) x0)
      ((‖B x0‖ / c * 1) • K (Φ (‖B x0‖ / c * u) x0)) u :=
    (hact.action.velocity x0 hx0 _).scomp u ((hasDerivAt_id' u).const_mul _)
  refine h1.congr_deriv ?_
  have hmem := orbit_mem hact hx0 hx0D (‖B x0‖ / c * u)
  rw [generator_eq hband hact hzero hAc hmem.1 hmem.2, unitField_apply, strengthSq_apply,
    norm_field_orbit hact hx0, smul_smul]
  congr 1
  field_simp

/-- The action time `μP` of one period `P = 2π/|μ|` is `±2π`. -/
theorem sameAngle_period {μ : ℝ} (hμ0 : μ ≠ 0) : SameAngle (μ * (2 * Real.pi / |μ|)) 0 := by
  rcases abs_cases μ with ⟨hab, -⟩ | ⟨hab, -⟩
  · refine ⟨1, ?_⟩
    rw [hab]
    field_simp
    ring
  · refine ⟨-1, ?_⟩
    rw [hab]
    field_simp
    push_cast
    ring

theorem orbit_periodic (hact : IsRegularAngularAction V B s I Φ K Ψ A a) {x0 : E3}
    (hx0 : x0 ∈ V) {μ : ℝ} (hμ0 : μ ≠ 0) :
    Function.Periodic (fun u => Φ (μ * u) x0) (2 * Real.pi / |μ|) := fun u => by
  show Φ (μ * (u + 2 * Real.pi / |μ|)) x0 = Φ (μ * u) x0
  rw [mul_add, hact.action.add x0 hx0, (hact.action.free x0 hx0 _).mpr (sameAngle_period hμ0)]

theorem orbit_contDiff (hband : IsRegularBand V B p s I)
    (hact : IsRegularAngularAction V B s I Φ K Ψ A a) {x0 : E3} (hx0 : x0 ∈ V) (μ : ℝ) :
    ContDiff ℝ ∞ (fun u => Φ (μ * u) x0) :=
  contDiff_iff_contDiffAt.mpr fun u => by
    have hU : univ ×ˢ V ∈ 𝓝 (μ * u, x0) :=
      (isOpen_univ.prod hband.equilibrium.isOpen).mem_nhds ⟨trivial, hx0⟩
    exact (hact.action.smooth.contDiffAt hU).comp (f := fun u : ℝ => (μ * u, x0)) u
      (by fun_prop)

theorem orbit_zero (hact : IsRegularAngularAction V B s I Φ K Ψ A a) {x0 : E3}
    (hx0 : x0 ∈ V) (μ : ℝ) : Φ (μ * 0) x0 = x0 := by
  rw [mul_zero, hact.action.zero x0 hx0]

/-- The closed unit-speed field line through a point of the band over `D`. -/
theorem exists_band_orbit (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) {x0 : E3} (hx0 : x0 ∈ V)
    (hx0D : s x0 ∈ D) :
    ∃ (γ : ℝ → E3) (P : ℝ), 0 < P ∧ Function.Periodic γ P ∧ ContDiff ℝ ∞ γ ∧
      (∀ u, γ u ∈ {z | z ∈ V ∧ s z ∈ D}) ∧ (∀ u, HasDerivAt γ (unitField B (γ u)) u) ∧
        γ 0 = x0 := by
  obtain ⟨c, hc, hAc⟩ := pairing_eq_const hband hleaves hact hD hzero
  have hm0 : ‖B x0‖ ≠ 0 := norm_ne_zero_iff.mpr (hband.equilibrium.nonzero x0 hx0)
  have hμ0 : ‖B x0‖ / c ≠ 0 := div_ne_zero hm0 hc
  exact ⟨_, _, div_pos Real.two_pi_pos (abs_pos.mpr hμ0), orbit_periodic hact hx0 hμ0,
    orbit_contDiff hband hact hx0 _, fun u => orbit_mem hact hx0 hx0D _,
    orbit_hasDerivAt hband hact hzero hc hAc hx0 hx0D, orbit_zero hact hx0 _⟩

end

end QS.ResonantBand
