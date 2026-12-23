module

public import QS.Proofs.FlatFrontierAnglePeriod
import QS.Proofs.FlatFrontierEstimatesChart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! Geometric coefficients are smooth and periodic in the meridional angle.
First and mixed derivatives of the lifted phase depend linearly on the slope. -/

public section

namespace QS.FrontierStrip

open Set Filter Topology FlatCollar
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ d.ε)
include hv hle

theorem over_base {f : E3 → F} (hs : ContDiffOn ℝ ∞ f d.regularSet) :
    SmoothPeriod ε d.L (fun y => f (d.base y)) := by
  have hb := base_period hv hle
  refine ⟨fun y hy => ?_,fun y hy => congrArg f (hb.step _ hy)⟩
  have hx : d.base y ∈ d.regularSet :=
    hv.regular_slab hle ⟨(y.1,y.2,0),⟨hy,trivial⟩,rfl⟩
  exact (hs.contDiffAt (hv.regular.isOpen.mem_nhds hx)).comp y (hb.smooth _ hy)

include hε

theorem scale_period : SmoothPeriod ε d.L d.scaleT := by
  have hm := (base_period hv hle).lift.partialM hε
  have ht := over_base hv hle hv.regular.smooth_T
  refine ⟨fun y hy => (hm.smooth y hy).inner ℝ (ht.smooth y hy),fun y hy => ?_⟩
  change inner ℝ (dm d.base (y+(0,d.L))) (d.frame.T (d.base (y+(0,d.L)))) =
    inner ℝ (dm d.base y) (d.frame.T (d.base y))
  rw [hm.step y hy,(base_period hv hle).step y hy]

theorem Lift.T {f : Plane → ℝ} (hf : Lift ε d.L f) :
    SmoothPeriod ε d.L (d.chartT f) := by
  have hm := hf.partialM hε
  have hs := scale_period hv hε hle
  refine ⟨fun y hy => ?_,fun y hy => ?_⟩
  · have hn := hv.scaleT_ne (y := y) ⟨(neg_nonpos.mpr hv.width.le).trans hy.1,hy.2.trans hle⟩
    exact ((hs.smooth _ hy).inv hn).smul (hm.smooth _ hy)
  · change (d.scaleT (y+(0,d.L)))⁻¹ • dm f (y+(0,d.L)) = (d.scaleT y)⁻¹ • dm f y
    rw [hs.step _ hy,hm.step _ hy]

omit hv hε hle in
theorem Lift.phase_lift {θ γ : Plane → ℝ} {L : ℝ}
    (ht : Lift ε L θ) (hg : Lift ε L γ) (r : ℝ) : Lift ε L (phase θ γ r) := by
  obtain ⟨a,ha⟩ := ht.step
  obtain ⟨b,hb⟩ := hg.step
  refine ⟨fun y hy => (contDiffAt_const.mul (ht.smooth y hy)).sub (hg.smooth y hy),
    r*a-b,fun y hy => ?_⟩
  unfold phase
  rw [ha y hy,hb y hy]
  ring

omit hv hε hle in
theorem T_linear (d : FlatCollar) {θ γ : Plane → ℝ} (r : ℝ) {y : Plane}
    (ht : DifferentiableAt ℝ θ y) (hg : DifferentiableAt ℝ γ y) :
    d.chartT (phase θ γ r) y = r * d.chartT θ y - d.chartT γ y := by
  have hp : DifferentiableAt ℝ (phase θ γ r) y := (ht.const_mul _).sub hg
  change (d.scaleT y)⁻¹ * dm (phase θ γ r) y =
    r * ((d.scaleT y)⁻¹ * dm θ y) - (d.scaleT y)⁻¹ * dm γ y
  rw [dm_eq hp,dm_eq ht,dm_eq hg]
  unfold phase
  rw [fderiv_fun_sub (ht.const_mul r) hg, fderiv_const_mul ht r,
    sub_apply,smul_apply,smul_eq_mul]
  ring

omit hv hε hle in
theorem X_linear {θ γ : Plane → ℝ} (r : ℝ) {y : Plane}
    (ht : DifferentiableAt ℝ θ y) (hg : DifferentiableAt ℝ γ y) :
    chartX (phase θ γ r) y = r * chartX θ y - chartX γ y := by
  have hp : DifferentiableAt ℝ (phase θ γ r) y := (ht.const_mul _).sub hg
  rw [chartX_eq hp,chartX_eq ht,chartX_eq hg]
  unfold phase
  rw [fderiv_fun_sub (ht.const_mul r) hg,fderiv_const_mul ht r,
    sub_apply,smul_apply,smul_eq_mul]

omit hv hle in
theorem J_linear {θ γ : Plane → ℝ} {L : ℝ} (ht : Lift ε L θ) (hg : Lift ε L γ)
    (d : FlatCollar) (r : ℝ) {y : Plane} (hy : y.1 ∈ Icc 0 ε) :
    d.phaseJ θ γ r y = r * d.chartT (chartX θ) y - d.chartT (chartX γ) y := by
  have he : (fun z => chartX (phase θ γ r) (y.1,z)) =
      (fun z => phase (chartX θ) (chartX γ) r (y.1,z)) :=
    funext fun z => X_linear r ((ht.smooth (y.1,z) hy).differentiableAt (by simp))
      ((hg.smooth (y.1,z) hy).differentiableAt (by simp))
  rw [← T_linear d r (((ht.X hε).smooth _ hy).differentiableAt (by simp))
    (((hg.X hε).smooth _ hy).differentiableAt (by simp))]
  unfold phaseJ chartT
  rw [he]

end QS.FrontierStrip
