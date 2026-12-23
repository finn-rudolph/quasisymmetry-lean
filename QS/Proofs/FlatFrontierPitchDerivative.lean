module

public import QS.Proofs.FlatFrontierPitch
public import QS.Proofs.FlatFrontierPrincipal
import QS.Proofs.JointBoozerLocal
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Proofs.JointBoozerActionVector
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination

/-! `IsodynamicJoinShear` forces a simple zero of the phase coefficient in the
aligned direction, at every meridian point simultaneously. -/

public section

namespace QS.FrontierMarked

open Set Filter Topology JointBoozer FlatCollar FrontierJets Translation
  FrontierStrip FrontierRows FlatFrontierComponents
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv hk

theorem pitchQ_ne (hJ2 : IsodynamicJoinShear) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) :
    deriv (pitchQ d k) d.t₀ ≠ 0 := by
  let a := fun t => (d.M : ℝ) * FrontierJets.A d t - d.N * FrontierJets.B d t
  let b := fun t => (k.1 : ℝ) * FrontierJets.B d t - k.2 * FrontierJets.A d t
  have ha : a d.t₀ ≠ 0 := by
    intro he
    apply pitchA_ne hv hk hv.frontier.mem
    change a d.t₀ / _ = 0
    rw [he,zero_div]
  have hh := hv.frontier.band.label.interval_open.mem_nhds hv.frontier.mem
  have he : pitchQ d k =ᶠ[𝓝 d.t₀] b / a := by
    filter_upwards [hh] with t ht
    have hD := rowDet_ne_zero (frameHyp_of_band hv.frontier.band)
      (hv.frontier.translation.family.chart t ht)
    exact div_div_div_cancel_right₀ hD _ _
  have hA := (((smooth_A hv).contDiffAt hh).differentiableAt (by simp)).hasDerivAt
  have hB := (((smooth_B hv).contDiffAt hh).differentiableAt (by simp)).hasDerivAt
  have h₁ := (hA.const_mul (d.M : ℝ)).sub (hB.const_mul (d.N : ℝ))
  have h₂ := (hB.const_mul (k.1 : ℝ)).sub (hA.const_mul (k.2 : ℝ))
  have hd : (k.1 : ℝ) * d.M - k.2 * d.N = 1 := by unfold IsComplement at hk; exact_mod_cast hk
  have hs := (shear_near hv hJ2 hj).self_of_nhds
  rw [he.deriv_eq]
  erw [(h₂.div h₁ ha).deriv]
  apply div_ne_zero _ (pow_ne_zero _ ha)
  intro h
  apply hs
  simp only [Pi.sub_apply] at h
  linear_combination h - (FrontierJets.A d d.t₀ * deriv (FrontierJets.B d) d.t₀ - FrontierJets.B d d.t₀ * deriv (FrontierJets.A d) d.t₀) * hd

omit hk in
theorem label_deriv (hG : d.IsLevelMap ε G) (m : ℝ) :
    deriv (fun z => d.s (G (d.base (z,m)))) 0 ≠ 0 := by
  let f (z : ℝ) := G (d.base (z,m))
  have hs : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  have hm : d.base (0,m) ∈ d.slab ε := ⟨(0,m,0),⟨hs,trivial⟩,rfl⟩
  have hx : f 0 ∈ d.V := hG.maps _ hm
  have hb := hv.frontier.band
  have hu := hb.label.isOpen.mem_nhds hx
  have hf : DifferentiableAt ℝ f 0 :=
    ((hG.smoothAt hm).differentiableAt (by simp)).comp 0 (f := fun z => d.χ (z,m,0))
      (hv.radial_deriv (in_box hv hG hs)).differentiableAt
  have ht := ((hv.primitive.smooth.contDiffAt hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 hf.hasDerivAt
  have h1 : fderiv ℝ d.Ψ (f 0) (deriv f 0) = 1 := by
    refine UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hG.width 0 hs) ht.hasDerivWithinAt
      ((hasDerivAt_id' 0).hasDerivWithinAt.congr ?_ ?_)
    · exact fun z hz => (level_at hv hG hz m).2.1
    · exact (level_at hv hG hs m).2.1
  have h2 := ((hb.label.smooth.contDiffAt hu).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt
  rw [radial_diff hv hx] at h1
  change deriv (d.s ∘ f) 0 ≠ 0
  rw [h2.deriv]
  exact right_ne_zero_of_mul_eq_one h1

include hG hθ

theorem phase_simple (hJ2 : IsodynamicJoinShear) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (m : ℝ) :
    deriv (fun z => d.phaseCoeff θ γ (pitchQ d k d.t₀) (z,m)) 0 ≠ 0 := by
  let x := d.base (0,m)
  have hx : x ∈ d.slab ε := ⟨(0,m,0),⟨⟨le_rfl,hG.width.le⟩,trivial⟩,rfl⟩
  have hr := hv.regular_slab hG.le_width hx
  let t (z : ℝ) := d.s (G (d.base (z,m)))
  have ht : t 0 = d.t₀ := by
    have h0 : x ∈ d.slab 0 := ⟨(0,m,0),⟨⟨le_rfl,le_rfl⟩,trivial⟩,rfl⟩
    change d.s (G x) = _
    rw [hG.join x h0]
    exact (show x ∈ leaf d.V d.s d.t₀ from hv.central ▸ h0).2
  have htd : deriv t 0 ≠ 0 := label_deriv hv hG m
  have htd' := (differentiableAt_of_deriv_ne_zero htd).hasDerivAt
  have hq : deriv (pitchQ d k) (t 0) ≠ 0 := ht.symm ▸ pitchQ_ne hv hk hJ2 hj
  have hqd := (differentiableAt_of_deriv_ne_zero hq).hasDerivAt.comp 0 htd'
  have hu : ContDiffAt ℝ ∞ (fun z => d.base (z,m)) 0 :=
    (hv.base_smooth (y := (0,m)) (in_box hv hG ⟨le_rfl,hG.width.le⟩)).comp 0
      (f := fun z => (z,m)) (contDiffAt_id.prodMk contDiffAt_const)
  have hstar : d.frame.star x ≠ 0 := by
    have hT := hv.regular.norm_T hr
    intro hz
    rw [Meridian.star,smul_eq_zero] at hz
    rcases hz with h|h
    · exact (hv.regular.b_pos hr).ne' h
    have he : inner ℝ (d.frame.T x) (d.frame.R x) = 0 := by
      rw [hv.regular.R_eq hr,real_inner_smul_right,Meridian.T,inner_cross_self_left,mul_zero]
    have H := congrArg (inner ℝ (d.frame.T x)) h
    rw [Meridian.P,inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right,he,hT,
      inner_zero_right] at H
    norm_num at H
  have hb := (hv.regular.b_pos hr).ne'
  let a (z : ℝ) := ‖d.frame.star (d.base (z,m))‖ ^ 2 / d.bRef (z,m) * pitchA d (t z)
  have ha : a 0 ≠ 0 := mul_ne_zero (div_ne_zero (pow_ne_zero 2
    (norm_ne_zero_iff.mpr hstar)) hb) (pitchA_ne hv hk (ht.symm ▸ hv.frontier.mem))
  have had : DifferentiableAt ℝ a 0 := by
    have H := hv.regular.isOpen.mem_nhds hr
    have hs := hv.regular.smooth_star.contDiffAt H
    have hb' := hv.regular.smooth_b.contDiffAt H
    exact (((((hs.norm_sq ℝ).div hb' hb).comp 0 hu).differentiableAt (by simp))).mul
      (((pitchA_smooth hv (ht.symm ▸ hv.frontier.mem)).differentiableAt
        (by simp)).comp 0 htd'.differentiableAt)
  have h := pitch_jet hv hG hk hθ (pitchQ d k d.t₀) m 1
  rw [iteratedDeriv_one,iteratedDeriv_one] at h
  rw [h]
  erw [(had.hasDerivAt.mul (hqd.const_sub (pitchQ d k d.t₀))).deriv]
  simp only [Function.comp_apply,ht,sub_self,mul_zero,zero_add]
  exact mul_ne_zero ha (neg_ne_zero.mpr (mul_ne_zero (pitchQ_ne hv hk hJ2 hj) htd))

end QS.FrontierMarked
