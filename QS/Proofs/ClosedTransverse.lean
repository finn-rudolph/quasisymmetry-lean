module

public import QS.Proofs.ClosedPhase
public import QS.Proofs.OpenLineVariation
import QS.Proofs.NonzeroJoinNormal
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The field `Z` has no zero on a critical line (step C4.2)

Let `ℓ` be a closed line of critical points on which `c_n ≠ 0` and
`∇F = T Y(F) ∇θ`. Then `Z ≠ 0` on `ℓ`. The form `(B - T∇θ) · dx` is carried
along `ℓ` by the flow, because `dp = dT = 0` there (step B3). If `Z` had a
zero on `ℓ`, then `B = T∇θ` on all of `ℓ`, so `∇F` and hence the
acceleration `(B · ∇)B = ∇F/2` would be parallel to `B` along `ℓ`. But a
closed curve whose acceleration is parallel to its velocity does not
exist: look at a maximum of `x · B/|B|`.

The file ends with the proof of `ClosedData` for the period and the
Fourier coefficients.
-/

namespace QS.Analytic

open Set Filter Topology JointBoozer OpenLine UnitFourier Complex NonzeroJoin

variable {U Γ L : Set E3} {B : E3 → E3} {p s T : E3 → ℝ} {D : Set ℝ}
    {φ : ℝ × E3 → E3} {x : E3} {n : ℤ}

private theorem tangent_max {γ : ℝ → E3} {t : ℝ}
    (hd : HasDerivAt γ (B (γ t)) t) (ha : DifferentiableAt ℝ B (γ t)) (hn : B (γ t) ≠ 0)
    (hm : IsLocalMax (fun r => inner ℝ (γ r) (B (γ r)) / ‖B (γ r)‖) t)
    (he : ∀ v, inner ℝ (B (γ t)) v = 0 → inner ℝ (fderiv ℝ B (γ t) (B (γ t))) v = 0) : False := by
  let b := B (γ t)
  let a := fderiv ℝ B (γ t) b
  have hb : HasDerivAt (fun r => B (γ r)) a t := ha.hasFDerivAt.comp_hasDerivAt t hd
  have hp := norm_pos_iff.mpr hn
  have hs : HasDerivAt (fun r => ‖B (γ r)‖) (inner ℝ b a / ‖b‖) t := by
    have H := hb.norm_sq.sqrt (pow_ne_zero 2 hp.ne')
    simpa [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      using H
  have hz := hm.hasDerivAt_eq_zero ((hd.inner ℝ hb).fun_div hs hp.ne')
  change ((inner ℝ (γ t) a + inner ℝ b b) * ‖b‖ -
    inner ℝ (γ t) b * (inner ℝ b a / ‖b‖)) / ‖b‖ ^ 2 = 0 at hz
  have hz' := he (‖b‖ ^ 2 • γ t - inner ℝ (γ t) b • b) (by
    change inner ℝ b _ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm b (γ t), mul_comm, sub_self])
  change inner ℝ a _ = 0 at hz'
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm (γ t) a,
    real_inner_comm b a] at hz'
  rw [real_inner_self_eq_norm_sq] at hz
  change 0 < ‖b‖ at hp
  field_simp at hz
  linarith [pow_pos hp 4]

/-- No closed field line has `∇p = 0` and `∇F` parallel to `B` at all of its
points: its acceleration would be parallel to its velocity. -/
public theorem no_straight_axis (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U)
    (hL : IsMagneticAxis U L B) (hp : ∀ z ∈ L, gradient p z = 0)
    (hf : ∀ z ∈ L, ∀ v, inner ℝ (B z) v = 0 → fderiv ℝ (F B) z v = 0) : False := by
  let f (z : E3) := inner ℝ z (B z) / ‖B z‖
  have hc : ContinuousOn f L := (continuousOn_id.inner (ha.continuousOn.mono hL.1)).div
    (ha.continuousOn.mono hL.1).norm (fun z hz => norm_ne_zero_iff.mpr (h.nonzero _ (hL.1 hz)))
  have hk := Analytic.isCompact_axis hL
  obtain ⟨sub,γ,_,hg,rfl,hd⟩ := hL
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hk.exists_isMaxOn (range_nonempty γ) hc
  have hm : IsLocalMax (fun r => f (γ r)) t := Filter.Eventually.of_forall fun r => ht ⟨r,rfl⟩
  have hx : γ t ∈ range γ := ⟨t,rfl⟩
  have hb := (ha _ (sub hx)).differentiableAt
  have hd' := (hg.contDiff.differentiable_one t).hasDerivAt
  rw [hd] at hd'
  apply tangent_max hd' hb (h.nonzero _ (sub hx)) hm
  intro v hv
  have he := inner_fderiv_sub_inner_fderiv B (γ t) (B (γ t)) v
  rw [h.equilibrium.balance _ (sub hx), hp _ hx, inner_zero_left, real_inner_comm (B (γ t)) _] at he
  have hs : fderiv ℝ (strengthSq B) (γ t) v = 0 := hf _ hx v hv
  rw [fderiv_strengthSq_apply' hb] at hs
  linarith

namespace WaveBand

variable (w : WaveBand U Γ B p s D φ T)

include w

private theorem dc_transport (hx : x ∈ U) (hc : Critical U Γ s D x) (t : ℝ) (v : E3)
    (hz : fderiv ℝ (mode B φ T n) (φ (t,x)) (fderiv ℝ (fun y => φ (t,y)) x v) = 0) :
    fderiv ℝ (mode B φ T n) x v = 0 := by
  let g (u : ℝ) := exp (freq n * (↑(t / u) : ℂ))
  have hg : DifferentiableAt ℝ g (T x) := by
    have hs : AnalyticAt ℝ (fun r => t / r) (T x) :=
      analyticAt_const.div analyticAt_id (w.per.pos x hx).ne'
    exact ((differentiableAt_const (freq n)).mul
      (ofRealCLM.differentiableAt.comp _ hs.differentiableAt)).cexp
  have ht := (w.per.analytic x hx).differentiableAt
  have hf : DifferentiableAt ℝ (fun z => φ (t,z)) x :=
    (w.per.flow.analytic hx t).differentiableAt.comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have he : mode B φ T n ∘ (fun z => φ (t,z)) =ᶠ[𝓝 x] fun z => (g ∘ T) z * mode B φ T n z := by
    filter_upwards [w.per.flow.isOpen.mem_nhds hx] with z hzu
    exact w.per.shift w.eq w.an n hzu t
  have H := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (f := fun z => φ (t,z)) x
    (w.per.mode_analytic w.an n _ (w.per.flow.mem hx t)).differentiableAt hf,
    fderiv_fun_mul (hg.comp x ht) (w.per.mode_analytic w.an n x hx).differentiableAt,
    fderiv_comp x hg ht, hc _ w.period] at H
  have hv := DFunLike.congr_fun H.symm v
  simpa [g,hz,exp_ne_zero] using hv

/-- Step C4.2. On a closed line of critical points on which `c_n ≠ 0`, and
on which `dc_l = 0` wherever `c_l = 0`, the field `Z` has no zero. -/
public theorem phase_ne (hL : IsMagneticAxis U L B) (hc : ∀ z ∈ L, Critical U Γ s D z)
    (hz : ∀ z ∈ L, ∀ l : ℤ, 0 < l → mode B φ T l z = 0 → fderiv ℝ (mode B φ T l) z = 0)
    (hn : 0 < n) (hcn : ∀ z ∈ L, mode B φ T n z ≠ 0) (hx : x ∈ L) :
    phaseField B (mode B φ T n) x ≠ 0 := by
  intro h0
  have he := phase_cross (w.eq.nonzero _ (hL.1 hx)) (w.dcY_ne (hL.1 hx) hn (hcn _ hx))
  rw [h0, cross_zero_right] at he
  have hb := sub_eq_zero.mp he.symm
  apply no_straight_axis w.eq w.an hL (fun z hz => w.dp_zero (hL.1 hz) (hc _ hz))
  intro z hzl v hv
  apply w.kill_strength (hL.1 hzl) (hc _ hzl) hn (hcn _ hzl) (hz _ hzl)
  obtain ⟨t,ht⟩ := (axis_times w.eq w.an w.per.flow hL hzl).2 x hx
  apply w.dc_transport (hL.1 hzl) (hc _ hzl) t
  have H := magnetic_pullback w.eq w.an w.per.flow (hL.1 hzl) v t
  rw [ht, hv, fderiv_eq_inner_gradient, w.dp_zero (hL.1 hzl) (hc _ hzl),
    inner_zero_left,mul_zero,add_zero] at H
  rw [ht,w.phase_slope (hL.1 hx) (hc _ hx) hn (hcn _ hx), ← hb, H, zero_smul]

/-- The period and the Fourier coefficients satisfy `ClosedData`. -/
public theorem data : ClosedData U Γ B p s D T (mode B φ T) where
  eq := w.eq
  an := w.an
  closed := w.closed
  band := w.band
  qs := w.qs
  varying := w.varying
  period := w.period
  pos := w.per.pos
  coeff := w.per.mode_analytic w.an
  weight := w.weight
  along := fun l _ hx => w.per.along_B w.eq w.an l hx
  propagate := fun l _ hL _ hx => w.per.propagate w.eq w.an l hL hx
  tangent := fun _ hi _ hx => w.tangent hi hx
  parallel := fun _ _ hi hj _ hx => w.parallel hi hj hx
  kill := fun _ _ _ => w.per.kill w.eq w.an
  flat := fun _ hx => w.flat hx
  transverse := by
    intro L hL hc hz n hn hcn
    refine ⟨phaseField B (mode B φ T n), w.phase_analytic hn,
      fun z hl => ⟨w.phase_ne hL hc hz hn hcn hl,phase_B _ _ _⟩, ?_⟩
    intro V m t sub _ hnv
    exact phase_const (fun z hzl => w.dcY_ne (sub hzl.1) hn (hnv _ hzl))

end WaveBand
end QS.Analytic
