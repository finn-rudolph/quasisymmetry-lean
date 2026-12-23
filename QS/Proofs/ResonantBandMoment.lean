module

public import QS.Proofs.ResonantBandClosure
import QS.Proofs.ResonantBandScalars
import QS.Proofs.ResonantBandOrbit
import QS.Proofs.ResonantBandReturn
import QS.Proofs.ResonantBandConstants
import QS.Proofs.ResonantBandPairing

/-! The moment argument in `ResonantAzimuthal`.

On the band over an open interval `D` of zero phase speed, `x = k'/k = 0` and
`y = τ - λ/2 = 0` (`frenet_moment`). Along the closed field line through a point
(`ResonantBandOrbit`), the identities `E' = 0`, `S' = 0` (`ResonantBandConstants`) and the
zero integral `∮ y/k² = 0` (`ResonantBandReturn`) give the hypotheses of
`FrenetHyp.orbit_rigid` (`ResonantBandScalars`, `ResonantBandEndgame`). Closure
(`closure_of_moment`, via `ClosedFrenetCircle`) then gives `τ = λ = 0`, and
`FrenetHyp.toFrameHyp` the frame hypotheses of the direct finish. -/

public section

namespace QS.ResonantBand

open Filter Topology InnerProductSpace Set
open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- On the band over an open interval of zero phase speed, `x = k'/k = 0` and `y = τ - λ/2 = 0`,
with `τ` the Frenet torsion of the field lines and `λ = curl T · T`. (Closure then gives
`τ = λ = 0`: `closure_of_moment`.) -/
theorem frenet_moment : ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasAngularLeaves V B s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction V B s I Φ K Ψ A a →
          ∀ D : Set ℝ, IsBandInterval I D → (∀ t ∈ D, a t = 0) →
            ∀ x ∈ V, s x ∈ D →
              frenetRate (unitField B) (logStrength B) x = 0 ∧
                2 * frenetTorsion (unitField B) (logStrength B) x = frenetTwist (unitField B) x := by
  intro V B p s I hband hleaves Φ K Ψ A a hact D hD hzero x0 hx0 hx0D
  have h := frenetHyp_band hband hleaves hact hD hzero
  obtain ⟨c, hc, hAc⟩ := pairing_eq_const hband hleaves hact hD hzero
  have hm0 : ‖B x0‖ ≠ 0 := norm_ne_zero_iff.mpr (hband.equilibrium.nonzero x0 hx0)
  have hμ0 : ‖B x0‖ / c ≠ 0 := div_ne_zero hm0 hc
  have hP : 0 < 2 * Real.pi / |‖B x0‖ / c| := div_pos Real.two_pi_pos (abs_pos.mpr hμ0)
  have h1 := h.orbit_rigid hP (orbit_periodic hact hx0 hμ0) (orbit_contDiff hband hact hx0 _)
    (fun u => orbit_mem hact hx0 hx0D _)
    (orbit_hasDerivAt hband hact hzero hc hAc hx0 hx0D)
    (fun z hz => energy_const V B p s I hband hleaves Φ K Ψ A a hact D hD hzero z hz.1 hz.2)
    (fun z hz => moment_const V B p s I hband hleaves Φ K Ψ A a hact D hD hzero z hz.1 hz.2)
    (zero_integral hband hleaves hact hD hzero hc hAc hx0 hx0D) 0
  simp only [orbit_zero hact hx0] at h1
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  rw [driftY_apply] at h2
  linarith

/-- `x = τ = λ = 0` on the band over `D` (moment argument, then closure). -/
theorem frenet_scalars_eq_zero (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) {x : E3} (hx : x ∈ V)
    (hxD : s x ∈ D) :
    frenetRate (unitField B) (logStrength B) x = 0 ∧
      frenetTorsion (unitField B) (logStrength B) x = 0 ∧ frenetTwist (unitField B) x = 0 :=
  ⟨(frenet_moment V B p s I hband hleaves Φ K Ψ A a hact D hD hzero x hx hxD).1,
    closure_of_moment hband hleaves hact hD hzero
      (frenet_moment V B p s I hband hleaves Φ K Ψ A a hact D hD hzero) hx hxD⟩

/-- The frame hypotheses of the direct finish on the band over `D`. -/
theorem frameHyp_band (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) :
    FrameHyp {y | y ∈ V ∧ s y ∈ D} (unitField B) (logStrength B) :=
  (frenetHyp_band hband hleaves hact hD hzero).toFrameHyp fun _ hy =>
    frenet_scalars_eq_zero hband hleaves hact hD hzero hy.1 hy.2

end

end QS.ResonantBand
