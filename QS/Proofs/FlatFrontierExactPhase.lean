module

public import QS.Proofs.FlatFrontierTrack
public import QS.Proofs.FlatFrontierFixedPressure
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! Differentiate the exact phase twice on an open component. Using
the unscaled meridional derivative here avoids a metric commutator. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip FrontierOrbit FlatFixed
open scoped ContDiff

noncomputable def phaseRate (θ γ : Plane → ℝ) (r : ℝ) (n : ℤ) (y : Plane) :=
  -(Complex.I * n * ((r * dm θ y - dm γ y : ℝ) : ℂ))

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {J : Set ℝ} {r : ℝ} (hJ : d.IsSlopeComponent ε k J r) {n : ℤ} {y : Plane} (hy : y.1 ∈ J)

theorem rate_X {L : ℝ} (he : 0 < ε) (ht : Lift ε L θ) (hg : Lift ε L γ)
    (hy' : y.1 ∈ Icc 0 ε) (r : ℝ) (n : ℤ) :
    Xder (phaseRate θ γ r n) y (phaseRate (chartX θ) (chartX γ) r n y) := by
  have ha := xder ((ht.partialM he).smooth y hy')
  have hb := xder ((hg.partialM he).smooth y hy')
  rw [mixed (ht.smooth y hy')] at ha
  rw [mixed (hg.smooth y hy')] at hb
  exact (((ha.const_mul r).sub hb).ofReal_comp.const_mul (Complex.I*n)).neg

include hv hG hk hθ hJ hy

theorem rate_sigma (n : ℤ) :
    dm (d.sigmaMode G n) y = phaseRate θ γ r n y * d.sigmaMode G n y := by
  have ha := phase_dm hv hG hk hθ hJ hy hv.sigma_smooth hJ.sigma n y.2
  have ht := smooth_meridian (hθ.smooth_θ y (hJ.mem_strip hy))
  have hg := smooth_meridian (hθ.smooth_γ y (hJ.mem_strip hy))
  have he : dm (phase θ γ r) y = r * dm θ y - dm γ y :=
    ((((ht.differentiableAt (by simp)).hasDerivAt.const_mul r).sub
      (hg.differentiableAt (by simp)).hasDerivAt)).deriv
  rw [Prod.mk.eta,he] at ha
  exact ha

theorem rate_sigma_X (n : ℤ) :
    let f := d.sigmaMode G n
    dm (chartX f) y = phaseRate (chartX θ) (chartX γ) r n y * f y +
      phaseRate θ γ r n y * chartX f y := by
  have hh : SmoothPeriod ε d.L (d.sigmaMode G n) := pulled_period hv hG hv.sigma_smooth _
  have hx := hJ.mem_strip hy
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  dsimp only
  rw [← mixed (hh.smooth _ hx)]
  apply HasDerivAt.deriv
  exact ((rate_X hG.width ht hg hx r n).mul (xder (hh.smooth _ hx))).congr_of_eventuallyEq
    ((hJ.open'.eventually_mem hy).mono fun z hz =>
      rate_sigma hv hG hk hθ hJ (y := (z,y.2)) hz n)

theorem rate_sigma_XX (n : ℤ) :
    let f := d.sigmaMode G n
    dm (chartX (chartX f)) y =
      phaseRate (chartX (chartX θ)) (chartX (chartX γ)) r n y * f y +
      2 * phaseRate (chartX θ) (chartX γ) r n y * chartX f y +
      phaseRate θ γ r n y * chartX (chartX f) y := by
  have hh : SmoothPeriod ε d.L (d.sigmaMode G n) := pulled_period hv hG hv.sigma_smooth _
  have hx := hJ.mem_strip hy
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  have hf := (hh.lift.X hG.width).smooth _ hx
  have ht' := (ht.X hG.width).lift
  have hg' := (hg.X hG.width).lift
  have ha := (rate_X hG.width ht' hg' hx r n).mul (xder (hh.smooth _ hx))
  have hb := (rate_X hG.width ht hg hx r n).mul (xder hf)
  dsimp only
  rw [← mixed hf]
  have hc : Xder (dm (chartX (d.sigmaMode G n))) y _ :=
    (ha.add hb).congr_of_eventuallyEq ((hJ.open'.eventually_mem hy).mono fun z hz =>
      rate_sigma_X hv hG hk hθ hJ (y := (z,y.2)) hz n)
  rw [chartX,hc.deriv]
  ring

end QS.FrontierRows
