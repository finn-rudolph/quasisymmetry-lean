module

public import QS.Proofs.FlatFrontierFixedPitch
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Nonzero derivative of the meridional advance, for either orientation
of the product chart, and its application to scalar azimuthal modes. -/

public section

namespace QS.FlatFixed

open Set Filter Topology MeasureTheory FlatCollar FrontierStrip FrontierMarked
open scoped ContDiff

theorem ne_integral {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hc : Continuous f)
    (hn : ∀ t, f t ≠ 0) : (∫ t in (0:ℝ)..L, f t) ≠ 0 := by
  let F (u : ℝ) := ∫ t in (0:ℝ)..u, f t
  have hd (u : ℝ) : HasDerivAt F (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  intro h
  have he : F 0 = F L := by simp [F,h]
  obtain ⟨t,-,ht⟩ := exists_hasDerivAt_eq_zero hL
    (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt).continuousOn he
    (fun u _ => hd u)
  exact hn t ht

theorem lift_zero {ε L : ℝ} {S : Plane → ℝ} (hε : 0 < ε) (hS : Lift ε L S) :
    (∫ t in (0:ℝ)..L, chartX (dm S) (0,t)) = 0 := by
  obtain ⟨c,hc⟩ := hS.step
  have hD := hS.partialM hε
  refine deriv_join hε (circuit_deriv L (fun t => hD.smooth (0,t) ⟨le_rfl,hε.le⟩))
    (hasDerivAt_const (0:ℝ) c) ?_
  intro z hz
  have hs : Continuous (fun t => dm S (z,t)) := continuous_iff_continuousAt.mpr fun t =>
    (hD.smooth (z,t) hz).continuousAt.comp (f := fun t => (z,t)) (by fun_prop)
  have hd (t : ℝ) : HasDerivAt (fun m => S (z,m)) (dm S (z,t)) t :=
    (((hS.smooth (z,t) hz).comp (f := fun m => (z,m)) t
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hs.intervalIntegrable _ _)]
  simpa only [Prod.mk_add_mk,zero_add,add_zero,add_sub_cancel_left] using
    congrArg (· - S (z,0)) (hc (z,0) hz)

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv hG hk hθ

theorem advance (hj : IsodynamicJoinShear)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) :
    (∫ m in (0:ℝ)..d.L, chartX (d.scaleT * d.omega) (0,m)) ≠ 0 := by
  let S := phase θ γ (pitchQ d k d.t₀)
  let a := d.scaleT
  let C := d.phaseCoeff θ γ (pitchQ d k d.t₀)
  let b := d.scaleT * d.omega
  have hε := hG.width
  have h0 : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,hε.le⟩
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  have hS : Lift ε d.L S := ht.phase_lift hg _
  have hm := hS.partialM hε
  have ha := scale_period hv hε hG.le_width
  have hw : SmoothPeriod ε d.L d.omega := over_base hv hG.le_width hv.regular.smooth_omega
  have hb : SmoothPeriod ε d.L b := ⟨fun y h => (ha.smooth y h).mul (hw.smooth y h),
    fun y h => by simp only [b,Pi.mul_apply,ha.step y h, hw.step y h]⟩
  have hs := hS.T hv hε hG.le_width
  have hC : SmoothPeriod ε d.L C := ⟨fun y h => (hs.smooth y h).sub (hw.smooth y h),
    fun y h => congrArg₂ (· - ·) (hs.step y h) (hw.step y h)⟩
  have hc {g : Plane → ℝ} (h : SmoothPeriod ε d.L g) :
      Continuous (fun m => chartX g (0,m)) := continuous_iff_continuousAt.mpr fun t =>
    ((h.lift.X hε).smooth (0,t) h0).continuousAt.comp (f := fun t => ((0:ℝ),t)) (by fun_prop)
  have hn (m : ℝ) : chartX (dm S) (0,m) - chartX b (0,m) ≠ 0 := by
    have H {g : Plane → ℝ} (h : SmoothPeriod ε d.L g) :
        HasDerivAt (fun z => g (z,m)) (chartX g (0,m)) 0 :=
      (((h.smooth (0,m) h0).comp (f := fun z => (z,m)) 0
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt
    have he := deriv_join hε ((H hm).sub (H hb)) ((H ha).mul (H hC)) (by
      intro z hz
      have hz' := hv.scaleT_ne (y := (z,m)) (in_box hv hG hz)
      change dm S (z,m) - d.scaleT (z,m) * d.omega (z,m) =
        d.scaleT (z,m) * ((d.scaleT (z,m))⁻¹ * dm S (z,m) - d.omega (z,m))
      rw [mul_sub,mul_inv_cancel_left₀ hz'])
    obtain ⟨hz,hn⟩ := aligned hv hG hk hθ hj hjet m
    change C (0,m) = 0 at hz
    change _ = _ * C (0,m) + d.scaleT (0,m) * chartX C (0,m) at he
    rw [he,hz,mul_zero,zero_add]
    exact mul_ne_zero (hv.scaleT_ne (in_box hv hG h0)) hn
  have h := ne_integral hv.length ((hc hm).sub (hc hb)) hn
  simp only [Pi.sub_apply] at h
  rw [intervalIntegral.integral_sub ((hc hm).intervalIntegrable _ _)
    ((hc hb).intervalIntegrable _ _), lift_zero hε hS,zero_sub] at h
  exact neg_ne_zero.mp h

omit hG hk hθ in
theorem mode_shear {a : Field} {n : ℤ} (hn : n ≠ 0) (ha : SmoothPeriod d.ε d.L a)
    (hadv : (∫ m in (0:ℝ)..d.L, chartX (d.scaleT * d.omega) (0,m)) ≠ 0)
    (he : ∀ y, (a y).im = -(n:ℝ) * (d.scaleT * d.omega) y) : CircuitShear d.L a := by
  have hh (m : ℝ) : (chartX a (0,m)).im =
      -(n:ℝ) * chartX (d.scaleT * d.omega) (0,m) := by
    have h0 : (0:ℝ) ∈ Icc 0 d.ε := ⟨le_rfl,hv.width.le⟩
    have ht := (scale_period hv hv.width le_rfl).smooth (0,m) h0
    have hw := (over_base hv le_rfl hv.regular.smooth_omega).smooth (0,m) h0
    have hd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
        (h : ContDiffAt ℝ ∞ f (0,m)) : HasDerivAt (fun z => f (z,m)) (chartX f (0,m)) 0 :=
      ((h.comp (f := fun z => (z,m)) 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by simp)).hasDerivAt
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hd (ha.smooth _ h0))).unique
      (((hd (f := d.scaleT*d.omega) (ht.mul hw)).const_mul (-(n:ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => he (z,m)))
  unfold CircuitShear
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul]
  exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn)) hadv

end QS.FlatFixed
