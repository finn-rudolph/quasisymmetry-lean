module

public import QS.Proofs.FlatFrontierPressure
public import QS.Proofs.FlatFrontierModeLocal
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.ZeroJoinDecay
import QS.Proofs.ZeroJoinFrame
import QS.Proofs.JointBoozerActionVector
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The phase relation is an identity of smooth signals before extracting a mode.
Its pullback error on each component is one and the same global Fourier error. -/

public section

namespace QS.FrontierMarked

open Set Filter Topology Translation FlatCollar FlatFrontierComponents
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
include hv hG

theorem orbit_continuous {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V)
    {ψ} (hψ : ψ ∈ Icc 0 ε) (m : ℝ) :
    Continuous (fun φ => (f (G (d.χ (ψ,m,φ))) : ℂ)) := by
  have ha := level_at hv hG hψ m
  have ht := hv.frontier.translation.action
  have he (φ : ℝ) := (ht.velocity _ ha.1 φ).continuousAt
  simp only [ha.2.2]
  exact Complex.continuous_ofReal.comp (hf.continuousOn.comp_continuous
    (continuous_iff_continuousAt.mpr he) (fun φ => (act_mem hv.frontier.band hv.frontier.translation ha.1 φ).1))

theorem error_mode {k : ℤ × ℤ} {θ γ : ℝ × ℝ → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {r : ℝ} {J} (hJ : d.IsSlopeComponent ε k J r) {n : ℤ} (hn : n ≠ 0)
    {ψ} (hψ : ψ ∈ J) (m : ℝ) :
    d.phaseCoeff θ γ r (ψ,m) * (Complex.I * n) * d.sourceMode G n (ψ,m) +
      ((d.pPrime G (ψ,m) / d.bRef (ψ,m) : ℝ) : ℂ) * d.sigmaMode G n (ψ,m) =
      modesOf (fun y => (d.sourceError G (d.χ y) : ℂ)) n (ψ,m) := by
  have hs := hJ.mem_strip hψ
  let f (φ : ℝ) := d.sourceG G (ψ,m,φ)
  let g (φ : ℝ) := d.sigma G (ψ,m,φ)
  let z (x) := fderiv ℝ d.source x (d.Z x)
  let h (φ : ℝ) := (z (G (d.χ (ψ,m,φ))) : ℂ)
  have hc : Continuous g := orbit_continuous hv hG hv.sigma_smooth hs m
  have hz : ContDiffOn ℝ ∞ z d.V :=
    (hv.source_smooth.fderiv_of_isOpen hv.frontier.band.label.isOpen
      (by simp : ∞ + 1 ≤ ∞)).clm_apply hv.frontier.translation.action.generator_smooth
  have hh : Continuous h := orbit_continuous hv hG hz hs m
  have hd : ∀ φ, HasDerivAt f (h φ) φ := by
    intro φ
    have ha := level_at hv hG hs m
    have ht := hv.frontier.translation.action
    have h1 := (hv.source_smooth.contDiffAt
      (hv.frontier.band.label.isOpen.mem_nhds ((act_mem hv.frontier.band hv.frontier.translation ha.1 φ).1))).differentiableAt (by simp)
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ
      (h1.hasFDerivAt.comp_hasDerivAt φ (ht.velocity _ ha.1 φ))
    simpa only [f,h,z,sourceG,ha.2.2,Function.comp_def,Complex.ofRealCLM_apply] using h2
  have hp : f (2*Real.pi) = f 0 := by
    have he := d.chart_add_two_pi hv (y := (ψ,m,0)) ⟨in_box hv hG hs,trivial⟩
    simpa [f,sourceG] using congrArg (fun x => (d.source (G x) : ℂ)) he
  have hi := fourierCoeffOn_two_pi_of_hasDerivAt hd hh hp hn
  let a := (d.phaseCoeff θ γ r (ψ,m) : ℂ)
  let b := ((d.pPrime G (ψ,m) / d.bRef (ψ,m) : ℝ) : ℂ)
  have he : (fun φ => (d.sourceError G (d.χ (ψ,m,φ)) : ℂ)) =
      (fun φ => a * h φ + b * g φ) := by
    funext φ
    simp only [error_at hv hG hθ hJ hψ,Complex.ofReal_add,Complex.ofReal_mul]
    rfl
  change a * (Complex.I * n) * fourierCoeffOn Real.two_pi_pos f n +
    b * fourierCoeffOn Real.two_pi_pos g n =
    fourierCoeffOn Real.two_pi_pos (fun φ => (d.sourceError G (d.χ (ψ,m,φ)) : ℂ)) n
  rw [he,fourierCoeffOn_add_of_continuous (f := fun φ => a * h φ) (g := fun φ => b * g φ) (continuous_const.mul hh) (continuous_const.mul hc),
    fourierCoeffOn.const_mul,fourierCoeffOn.const_mul,← hi]
  ring

theorem phase_source {k : ℤ × ℤ} {θ γ : ℝ × ℝ → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    (hs : d.ScalarBound 1 d.source) :
    d.ModeBoundOn 2 {p | ∃ J r, d.IsSlopeComponent ε k J r ∧
        p = (J, fun n y => (d.phaseCoeff θ γ r y : ℂ) * (Complex.I * n) * d.sourceMode G n y +
          ((d.pPrime G y / d.bRef y : ℝ) : ℂ) * d.sigmaMode G n y)} := by
  refine ((hG.source_error hv hs).modes hv).restrict ?_
  rintro _ ⟨J,r,hJ,rfl⟩ n hn y hy
  filter_upwards [continuousAt_fst.preimage_mem_nhds (hJ.open'.mem_nhds hy)] with z hz
  exact error_mode hv hG hθ hJ hn (ψ := z.1) hz z.2

end QS.FrontierMarked
