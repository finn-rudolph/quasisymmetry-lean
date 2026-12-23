module

public import QS.Proofs.ResonantBandScalars
public import QS.Proofs.ResonantBandFrenet
import QS.Proofs.ResonantBandClosure
import QS.Proofs.ResonantBandOrbit
import QS.Proofs.ResonantBandCommute
import QS.Proofs.ResonantBandJets
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The two constants of the moment argument in `ResonantAzimuthal`.

`E' = 0`: `Tλ = 0` on the band (`Bλ = 0`), so `Vλ` is constant along the field lines
(`[T, V] = 0`, `FrenetHyp.along_V_along`), and `Vλ = 4E'` (`jet_energy`) integrates to zero over
a closed orbit (`FrenetHyp.orbit_eq_zero`). `S' = 0`: now `E' ≡ 0`, so `VE` is constant along the
field lines, and `VE = S'` (`jet_moment`) integrates to zero. For `D = V + λT` we have `DE = VE`
since `E' ≡ 0`. -/

public section

namespace QS.ResonantBand

open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

open Filter Topology

/-- On the band over `D`: `Tλ = 0` for `λ = curl T · T` (`Bλ = 0`, `λ = J·B/|B|²`). -/
theorem fderiv_frenetTwist_along (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) {z : E3} (hz : z ∈ V)
    (hzD : s z ∈ D) : fderiv ℝ (frenetTwist (unitField B)) z (unitField B z) = 0 := by
  have h := frenetHyp_band hband hleaves hact hD hzero
  have hev : frenetTwist (unitField B) =ᶠ[𝓝 z] twistB B :=
    eventually_of_mem (h.isOpen.mem_nhds ⟨hz, hzD⟩) fun y hy =>
      frenetTwist_eq hband hleaves hact hD hzero hy.1 hy.2
  rw [hev.fderiv_eq, unitField_apply, map_smul,
    fderiv_twistB_field hband hleaves hact hD hzero hz hzD, smul_zero]

/-- `E = x² + y² + k²/4` is constant along the field lines on the band over `D`. -/
theorem energy_const : ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasAngularLeaves V B s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction V B s I Φ K Ψ A a →
          ∀ D : Set ℝ, IsBandInterval I D → (∀ t ∈ D, a t = 0) →
            ∀ z ∈ V, s z ∈ D →
              fderiv ℝ (energyF (unitField B) (logStrength B)) z (unitField B z) = 0 := by
  intro V B p s I hband hleaves Φ K Ψ A a hact D hD hzero z hz hzD
  have h := frenetHyp_band hband hleaves hact hD hzero
  set W := {y | y ∈ V ∧ s y ∈ D} with hW
  set T := unitField B with hT
  set f := logStrength B with hf
  have hlam : ∀ y ∈ W, fderiv ℝ (frenetTwist T) y (T y) = 0 := fun y hy =>
    fderiv_frenetTwist_along hband hleaves hact hD hzero hy.1 hy.2
  obtain ⟨γ, P, hP, hper, hγs, hγW, hγd, hγ0⟩ :=
    exists_band_orbit hband hleaves hact hD hzero hz hzD
  have hG : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (frenetTwist T) y (cross (T y) (gradient f y))) W :=
    (h.contDiffOn_twist.fderiv_of_isOpen h.isOpen (by simp)).clm_apply h.contDiffOn_V
  have hg : ContDiffOn ℝ ∞ (fun y => 4 * energyF T f y) W :=
    contDiffOn_const.mul h.contDiffOn_energyF
  have hrel : ∀ y ∈ W, fderiv ℝ (frenetTwist T) y (cross (T y) (gradient f y)) =
      fderiv ℝ (fun y => 4 * energyF T f y) y (T y) := fun y hy => by
    rw [fderiv_const_mul (h.differentiableAt_of h.contDiffOn_energyF hy),
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact jet_energy W T f h hlam y hy
  have h1 := h.orbit_eq_zero hP hper hγW hγd hg hG
    (fun y hy => h.along_V_along h.contDiffOn_twist hlam hy) hrel
  rw [hγ0, hrel z ⟨hz, hzD⟩, fderiv_const_mul (h.differentiableAt_of h.contDiffOn_energyF
    ⟨hz, hzD⟩), ContinuousLinearMap.smul_apply, smul_eq_mul] at h1
  linarith

/-- The first moment `S = 2(yx' - xy') - (4E - k²/2)y` is constant along the field
lines on the band over `D`. -/
theorem moment_const : ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsRegularBand V B p s I → HasAngularLeaves V B s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction V B s I Φ K Ψ A a →
          ∀ D : Set ℝ, IsBandInterval I D → (∀ t ∈ D, a t = 0) →
            ∀ z ∈ V, s z ∈ D →
              fderiv ℝ (momentF (unitField B) (logStrength B)) z (unitField B z) = 0 := by
  intro V B p s I hband hleaves Φ K Ψ A a hact D hD hzero z hz hzD
  have h := frenetHyp_band hband hleaves hact hD hzero
  set W := {y | y ∈ V ∧ s y ∈ D} with hW
  set T := unitField B with hT
  set f := logStrength B with hf
  have hlam : ∀ y ∈ W, fderiv ℝ (frenetTwist T) y (T y) = 0 := fun y hy =>
    fderiv_frenetTwist_along hband hleaves hact hD hzero hy.1 hy.2
  have hE : ∀ y ∈ W, fderiv ℝ (energyF T f) y (T y) = 0 := fun y hy =>
    energy_const V B p s I hband hleaves Φ K Ψ A a hact D hD hzero y hy.1 hy.2
  obtain ⟨γ, P, hP, hper, hγs, hγW, hγd, hγ0⟩ :=
    exists_band_orbit hband hleaves hact hD hzero hz hzD
  have hG : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (energyF T f) y (cross (T y) (gradient f y))) W :=
    (h.contDiffOn_energyF.fderiv_of_isOpen h.isOpen (by simp)).clm_apply h.contDiffOn_V
  have hrel := jet_moment W T f h hlam hE
  have h1 := h.orbit_eq_zero hP hper hγW hγd h.contDiffOn_momentF hG
    (fun y hy => h.along_V_along h.contDiffOn_energyF hE hy) hrel
  rw [hγ0, hrel z ⟨hz, hzD⟩] at h1
  exact h1

end

end QS.ResonantBand
