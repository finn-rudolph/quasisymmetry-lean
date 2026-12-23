module

public import QS.Proofs.FlatFrontierPitch
public import QS.Proofs.FlatFrontierFixedCircuit
import QS.Proofs.FlatFrontierTrace
import QS.Proofs.JointBoozerFrame
import QS.Proofs.ZeroJoinMeridianComponents
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

/-! Circuit shear from `IsodynamicJoinShear` and the phase estimates. The jump of the phase is
constant on the half-strip. At the aligned slope the transverse derivative of the phase
coefficient is nowhere zero. Consequently so is the derivative of the reference advance
integrated over a turn. -/

public section

namespace QS.FlatFixed

open Set Filter Topology MeasureTheory FlatCollar FrontierStrip FrontierMarked
open scoped ContDiff

theorem deriv_join {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b : E} {ε : ℝ} (hε : 0 < ε) (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (he : ∀ t ∈ Icc 0 ε, f t = g t) : a = b := by
  have ht := uniqueDiffOn_Icc hε 0 ⟨le_rfl,hε.le⟩
  exact ((hf.hasDerivWithinAt.congr (f₁ := g) (fun t h => (he t h).symm)
    (he 0 ⟨le_rfl,hε.le⟩).symm).derivWithin ht).symm.trans (hg.hasDerivWithinAt.derivWithin ht)

section Join

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv hk

/-- In a unimodular basis the slope derivative is the same Wronskian,
divided by the square of a nonzero transverse coefficient. -/
theorem pitchQ_deriv (hj : IsodynamicJoinShear)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) :
    deriv (pitchQ d k) d.t₀ ≠ 0 := by
  let a := FrontierJets.A d
  let b := FrontierJets.B d
  let u (t : ℝ) := (d.M : ℝ) * a t - d.N * b t
  let v (t : ℝ) := (k.1 : ℝ) * b t - k.2 * a t
  have hU := hv.frontier.band.label.interval_open.mem_nhds hv.frontier.mem
  have ha := ((FrontierJets.smooth_A hv).contDiffAt hU).differentiableAt (by simp)
  have hb := ((FrontierJets.smooth_B hv).contDiffAt hU).differentiableAt (by simp)
  have hu : HasDerivAt u ((d.M : ℝ)*deriv a d.t₀ - d.N*deriv b d.t₀) d.t₀ :=
    (ha.hasDerivAt.const_mul _).sub (hb.hasDerivAt.const_mul _)
  have hv' : HasDerivAt v ((k.1 : ℝ)*deriv b d.t₀ - k.2*deriv a d.t₀) d.t₀ :=
    (hb.hasDerivAt.const_mul _).sub (ha.hasDerivAt.const_mul _)
  have hun : u d.t₀ ≠ 0 := fun h =>
    pitchA_ne hv hk hv.frontier.mem (by unfold pitchA; rw [show (d.M:ℝ) * FrontierJets.A d d.t₀ -
      d.N * FrontierJets.B d d.t₀ = 0 from h,zero_div])
  have he : pitchQ d k =ᶠ[𝓝 d.t₀] v / u := by
    filter_upwards [hU] with t ht
    have hn := JointBoozer.rowDet_ne_zero (JointBoozer.frameHyp_of_band hv.frontier.band)
      (hv.frontier.translation.family.chart t ht)
    exact div_div_div_cancel_right₀ hn _ _
  have hdet : (k.1:ℝ)*d.M - k.2*d.N = 1 := by unfold IsComplement at hk; exact_mod_cast hk
  have hs : a d.t₀ * deriv b d.t₀ - b d.t₀ * deriv a d.t₀ ≠ 0 :=
    (FrontierJets.shear_near hv hj hjet).self_of_nhds
  rw [he.deriv_eq,(hv'.div hu hun).deriv]
  refine div_ne_zero (fun heq => hs ?_) (pow_ne_zero _ hun)
  dsimp only [v,u] at heq
  linear_combination heq - (a d.t₀ * deriv b d.t₀ - b d.t₀ * deriv a d.t₀) * hdet

omit hk in
theorem join_mem (m : ℝ) : d.base (0,m) ∈ leaf d.V d.s d.t₀ :=
  hv.central ▸ (show d.base (0,m) ∈ d.slab 0 from ⟨(0,m,0),⟨⟨le_rfl,le_rfl⟩,trivial⟩,rfl⟩)

include hG

omit hk in
theorem label_jet (m : ℝ) :
    d.s (G (d.base (0,m))) = d.t₀ ∧
    HasDerivAt (fun z => d.s (G (d.base (z,m)))) (d.w d.t₀)⁻¹ 0 := by
  let x (z : ℝ) := G (d.base (z,m))
  have h0 : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  have hx : d.base (0,m) ∈ d.slab ε := ⟨(0,m,0),⟨h0,trivial⟩,rfl⟩
  have hx₀ : x 0 = d.base (0,m) := hG.join _ (by rw [hv.central]; exact join_mem hv m)
  have ht : d.s (x 0) = d.t₀ := (congrArg d.s hx₀).trans (join_mem hv m).2
  have hx' := ((hG.smoothAt hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    (hv.radial_deriv (m := m) (φ := 0) (in_box hv hG h0))
  have hx₁ : DifferentiableAt ℝ x 0 := hx'.differentiableAt
  have hn := hv.frontier.band.label.isOpen.mem_nhds (hG.maps _ hx)
  have hψ := ((hv.primitive.smooth.contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hx₁.hasDerivAt
  have he : fderiv ℝ d.Ψ (x 0) (deriv x 0) = 1 := by
    refine deriv_join hG.width hψ (hasDerivAt_id' 0) ?_
    intro z hz
    exact (hG.level _ (show d.base (z,m) ∈ d.slab ε from ⟨_,⟨hz,trivial⟩,rfl⟩)).trans
      (hv.chart (z,m,0) ⟨in_box hv hG hz,trivial⟩).2.2.2.1
  rw [radial_diff hv (show x 0 ∈ d.V from hG.maps _ hx),ht] at he
  refine ⟨ht, ((hv.frontier.band.label.smooth.contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hx₁.hasDerivAt |>.congr_deriv ?_⟩
  exact eq_inv_of_mul_eq_one_right he

omit hk in
theorem join_strength (m : ℝ) :
    ‖d.frame.star (d.base (0,m))‖ ^ 2 = strengthSq d.B (d.base (0,m)) := by
  have hh := (FrontierStrip.trace hv (hG.delta_bound hv) m).2 0
  have h := congrArg norm hh
  rw [norm_iteratedFDeriv_zero,norm_zero,norm_eq_zero] at h
  change strengthSq d.B (G (d.base (0,m))) - _ = 0 at h
  rw [hG.join _ (by rw [hv.central]; exact join_mem hv m)] at h
  exact (sub_eq_zero.mp h).symm

include hθ

/-- The nonvanishing linear jet at alignment. -/
theorem aligned (hj : IsodynamicJoinShear)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (m : ℝ) :
    let a := d.phaseCoeff θ γ (pitchQ d k d.t₀)
    a (0,m) = 0 ∧ chartX a (0,m) ≠ 0 := by
  let r := pitchQ d k d.t₀
  let x (z : ℝ) := d.base (z,m)
  let t (z : ℝ) := d.s (G (x z))
  have hm : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,hG.width.le⟩
  have hx : x 0 ∈ d.slab ε := ⟨(0,m,0),⟨hm,trivial⟩,rfl⟩
  have hu := hv.regular_slab hG.le_width hx
  obtain ⟨ht,ht'⟩ := label_jet hv hG m
  change t 0 = d.t₀ at ht
  have htm : t 0 ∈ d.I := ht.symm ▸ hv.frontier.mem
  have hq : ContDiffAt ℝ ∞ (pitchQ d k) (t 0) :=
    (pitchB_smooth hv k htm).div (pitchA_smooth hv htm) (pitchA_ne hv hk htm)
  have hq' := (hq.differentiableAt (by simp)).hasDerivAt.comp 0 ht'
  have hb := hv.regular.smooth_b.contDiffAt (hv.regular.isOpen.mem_nhds hu)
  have hd : DifferentiableAt ℝ x 0 := (hv.radial_deriv (m := m) (φ := 0) (in_box hv hG hm)).differentiableAt
  have hd₁ : DifferentiableAt ℝ (fun z => ‖d.frame.star (x z)‖^2 / d.bRef (z,m) *
      pitchA d (t z)) 0 :=
    (((((hG.star_smooth hv hx).norm_sq ℝ).div hb (hv.regular.b_pos hu).ne').differentiableAt
      (by simp)).comp 0 hd).mul (((pitchA_smooth hv htm).differentiableAt
        (by simp)).comp 0 ht'.differentiableAt)
  have hp := (hd₁.hasDerivAt.mul (hq'.const_sub r)).deriv
  have h₀ := pitch_jet hv hG hk hθ r m 0
  have h₁ := pitch_jet hv hG hk hθ r m 1
  rw [iteratedDeriv_one,iteratedDeriv_one] at h₁
  dsimp only [Function.comp_apply,Pi.mul_apply] at hp
  change t 0 = d.t₀ at ht
  change d.phaseCoeff θ γ r (0,m) = ‖d.frame.star (x 0)‖^2 / d.bRef (0,m) *
    pitchA d (t 0) * (r - pitchQ d k (t 0)) at h₀
  have hz : r - pitchQ d k (t 0) = 0 := by rw [ht]; exact sub_self _
  rw [hz,mul_zero] at h₀
  have he : (fun z => ‖d.frame.star (x z)‖ ^ 2 / d.bRef (z,m) * pitchA d (t z) *
    (r - pitchQ d k (t z))) =
    (fun z => ‖d.frame.star (x z)‖ ^ 2 / d.bRef (z,m) * pitchA d (t z)) *
    (fun z => r - pitchQ d k (t z)) := rfl
  change deriv (fun z => d.phaseCoeff θ γ r (z,m)) 0 =
    deriv (fun z => ‖d.frame.star (x z)‖ ^ 2 / d.bRef (z,m) * pitchA d (t z) *
    (r - pitchQ d k (t z))) 0 at h₁
  rw [he,hp] at h₁
  have hs : ‖d.frame.star (x 0)‖ ^ 2 ≠ 0 := (join_strength hv hG m).trans_ne
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hv.frontier.band.equilibrium.nonzero _ (join_mem hv m).1)))
  refine ⟨h₀, h₁.trans_ne ?_⟩
  rw [hz,mul_zero,zero_add,ht]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hs (hv.regular.b_pos hu).ne')
    (pitchA_ne hv hk hv.frontier.mem)) (neg_ne_zero.mpr (mul_ne_zero
      (pitchQ_deriv hv hk hj hjet) (inv_ne_zero (hv.positive _ hv.frontier.mem).ne')))

end Join

end QS.FlatFixed
