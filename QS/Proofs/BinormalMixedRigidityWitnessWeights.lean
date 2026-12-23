module

public import QS.Proofs.BinormalMixedRigidityWitnessLevel
import QS.Proofs.FillingExampleBoozer
import QS.Proofs.FillingExampleSolid
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.RotationExampleOrbit
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Reparametrizing the parabolic meridian. The q component scales as ρ², so the determinant
of the radial and angular velocities becomes ρ² (1 + cos² α). Its strict
positivity gives the sign of the meridian weight used in the Boozer chart. -/

@[expose] public section

namespace QS.BinormalMixedRigidityWitness.Leaf

open Real FillingExample RotationExample CoreExample
open scoped ContDiff

noncomputable section

variable (A : Axi) (ρ : ℝ → ℝ)

/-- The meridian point `q = R²`. -/
def m1 (α : ℝ) : ℝ := 1 + (ρ α)^2 * cos α
/-- The meridian point `z`. -/
def m2 (α : ℝ) : ℝ := ρ α * sin α
def dm1 (α : ℝ) : ℝ := 2 * ρ α * deriv ρ α * cos α - (ρ α)^2 * sin α
def dm2 (α : ℝ) : ℝ := deriv ρ α * sin α + ρ α * cos α
/-- `∂_q g` on the level. -/
def gt (α : ℝ) : ℝ := A.Pv (m1 ρ α) (m2 ρ α)
/-- `∂_z g` on the level. -/
def gz (α : ℝ) : ℝ := A.Zv (m1 ρ α) (m2 ρ α)
/-- `|∇Ψ|²` on the level. -/
def nrm (α : ℝ) : ℝ := 4 * m1 ρ α * gt A ρ α ^ 2 + gz A ρ α ^ 2
/-- The `b` row of the meridian velocity. -/
def num (α : ℝ) : ℝ := gz A ρ α * dm1 ρ α / (2 * m1 ρ α) - 2 * gt A ρ α * dm2 ρ α
/-- The meridian weight. -/
def wt (α : ℝ) : ℝ := -num A ρ α * (nrm A ρ α + 1) / nrm A ρ α
def beta : ℝ := prim (num A ρ) (2 * π) / (2 * π)
def kappa : ℝ := prim (wt A ρ) (2 * π) / (2 * π)
def ang : ℝ → ℝ := reparam (wt A ρ)
def ang' : ℝ → ℝ := reparamDeriv (wt A ρ)
/-- The azimuthal shift. -/
def shift (θ : ℝ) : ℝ := beta A ρ * θ - prim (num A ρ) (ang A ρ θ)
def shift' (θ : ℝ) : ℝ := beta A ρ - num A ρ (ang A ρ θ) * ang' A ρ θ
/-- The chart of the level. -/
def chart (u : ℝ × ℝ) : E3 :=
  frame (u.2 + shift A ρ u.1) (√(m1 ρ (ang A ρ u.1))) 0 (m2 ρ (ang A ρ u.1))

/-- The standing hypotheses. -/
structure Hyp (A : Axi) (r t : ℝ) (ρ : ℝ → ℝ) : Prop where
  good : A.Good
  rad : IsLevel A r t ρ
  loc : Local A r

variable {A ρ} {r t : ℝ}

namespace Hyp

variable (h : Hyp A r t ρ)
include h

theorem m1_pos (α : ℝ) : 0 < m1 ρ α := h.loc.qpos (h.rad.lt α).le

theorem hasDerivAt_rho (α : ℝ) : HasDerivAt ρ (deriv ρ α) α :=
  ((h.rad.smooth.differentiable (by simp)) α).hasDerivAt

theorem continuous_deriv_rho : Continuous (deriv ρ) := h.rad.smooth.continuous_deriv (by simp)

theorem deriv_rho_periodic : Function.Periodic (deriv ρ) (2 * π) := fun α => by
  rw [← deriv_comp_add_const]
  congr 1
  funext x; exact h.rad.periodic x

theorem hasDerivAt_m1 (α : ℝ) : HasDerivAt (m1 ρ) (dm1 ρ α) α := by
  have := (((h.hasDerivAt_rho α).pow 2).mul (hasDerivAt_cos α)).const_add 1
  refine this.congr_deriv ?_
  norm_num [dm1]; ring

theorem hasDerivAt_m2 (α : ℝ) : HasDerivAt (m2 ρ) (dm2 ρ α) α := by
  have := (h.hasDerivAt_rho α).mul (hasDerivAt_sin α)
  refine this.congr_deriv ?_
  simp only [dm2]

theorem hasDerivAt_R (α : ℝ) :
    HasDerivAt (fun α => √(m1 ρ α)) (dm1 ρ α / (2 * √(m1 ρ α))) α :=
  (h.hasDerivAt_m1 α).sqrt (h.m1_pos α).ne'

theorem contDiff_rho1 : ContDiff ℝ 1 ρ := h.rad.smooth.of_le (by simp)

theorem contDiff_m1 : ContDiff ℝ 1 (m1 ρ) := contDiff_const.add ((h.contDiff_rho1.pow 2).mul contDiff_cos)

theorem contDiff_m2 : ContDiff ℝ 1 (m2 ρ) := h.contDiff_rho1.mul contDiff_sin

theorem contDiff_R : ContDiff ℝ 1 (fun α => √(m1 ρ α)) :=
  h.contDiff_m1.sqrt fun α => (h.m1_pos α).ne'

theorem continuous_m1 : Continuous (m1 ρ) := h.contDiff_m1.continuous

theorem continuous_m2 : Continuous (m2 ρ) := h.contDiff_m2.continuous

theorem continuous_dm1 : Continuous (dm1 ρ) :=
  (((continuous_const.mul h.rad.smooth.continuous).mul h.continuous_deriv_rho).mul
    continuous_cos).sub ((h.rad.smooth.continuous.pow 2).mul continuous_sin)

theorem continuous_dm2 : Continuous (dm2 ρ) :=
  (h.continuous_deriv_rho.mul continuous_sin).add (h.rad.smooth.continuous.mul continuous_cos)

theorem continuous_comp {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (Set.Ioi 0)) :
    Continuous fun α => c (m1 ρ α) :=
  hc.continuousOn.comp_continuous h.continuous_m1 h.m1_pos

theorem continuous_gt : Continuous (gt A ρ) := by
  obtain ⟨d0, d1, d2, d3⟩ := h.good.d_smooth
  have hz := h.continuous_m2
  exact (((h.continuous_comp d0).add ((h.continuous_comp d1).mul (hz.pow 2))).add
    ((h.continuous_comp d2).mul (hz.pow 4))).add ((h.continuous_comp d3).mul (hz.pow 6))

theorem continuous_gz : Continuous (gz A ρ) := by
  obtain ⟨-, c1, c2, c3⟩ := h.good.c_smooth
  have hz := h.continuous_m2
  exact (((continuous_const.mul (h.continuous_comp c1)).mul hz).add
    ((continuous_const.mul (h.continuous_comp c2)).mul (hz.pow 3))).add
    ((continuous_const.mul (h.continuous_comp c3)).mul (hz.pow 5))

theorem m1_periodic : Function.Periodic (m1 ρ) (2 * π) := fun α => by
  simp only [m1, h.rad.periodic α, cos_add_two_pi]

theorem m2_periodic : Function.Periodic (m2 ρ) (2 * π) := fun α => by
  simp only [m2, h.rad.periodic α, sin_add_two_pi]

theorem dm1_periodic : Function.Periodic (dm1 ρ) (2 * π) := fun α => by
  simp only [dm1, h.deriv_rho_periodic α, h.rad.periodic α, cos_add_two_pi, sin_add_two_pi]

theorem dm2_periodic : Function.Periodic (dm2 ρ) (2 * π) := fun α => by
  simp only [dm2, h.deriv_rho_periodic α, h.rad.periodic α, cos_add_two_pi, sin_add_two_pi]

theorem gt_periodic : Function.Periodic (gt A ρ) (2 * π) := fun α => by
  simp only [gt, h.m1_periodic α, h.m2_periodic α]

theorem gz_periodic : Function.Periodic (gz A ρ) (2 * π) := fun α => by
  simp only [gz, h.m1_periodic α, h.m2_periodic α]

theorem nrm_periodic : Function.Periodic (nrm A ρ) (2 * π) := fun α => by
  simp only [nrm, h.m1_periodic α, h.gt_periodic α, h.gz_periodic α]

theorem num_periodic : Function.Periodic (num A ρ) (2 * π) := fun α => by
  simp only [num, h.m1_periodic α, h.gt_periodic α, h.gz_periodic α, h.dm1_periodic α,
    h.dm2_periodic α]

theorem wt_periodic : Function.Periodic (wt A ρ) (2 * π) := fun α => by
  simp only [wt, h.num_periodic α, h.nrm_periodic α]

/-! ### Signs -/

/-- The level is tangent to the meridian velocity. -/
theorem tangent (α : ℝ) : gt A ρ α * dm1 ρ α + gz A ρ α * dm2 ρ α = 0 := by
  have hd := LevelChart.hasDerivAt_g_comp h.good (h.hasDerivAt_m1 α) (h.hasDerivAt_m2 α) (h.m1_pos α)
  have hc : (fun α => A.g (m1 ρ α) (m2 ρ α)) = fun _ => t := funext fun α => h.rad.level α
  rw [hc] at hd
  have := hd.unique (hasDerivAt_const α t)
  simp only [gt, gz]; linarith

theorem radial_pos (α : ℝ) :
    0 < 2 * ρ α * cos α * gt A ρ α + sin α * gz A ρ α := by
  have hρ := h.rad.pos α
  have hlen := len_pos (y := phase α) (by rw [phase_size]; norm_num) hρ
  have hs := h.loc.slope _ _ hlen (h.rad.lt α).le
  apply pos_of_mul_pos_right _ hρ.le
  change 0 < 2*((ρ α)^2*cos α) * gt A ρ α + (ρ α*sin α) * gz A ρ α at hs
  linarith

theorem nrm_pos (α : ℝ) : 0 < nrm A ρ α := by
  have ha := h.radial_pos α
  have hm := h.m1_pos α
  unfold nrm
  by_contra hn
  push Not at hn
  have h1 : gt A ρ α ^ 2 * m1 ρ α ≤ 0 := by nlinarith [sq_nonneg (gz A ρ α)]
  have h2 : gt A ρ α = 0 := by
    have : gt A ρ α ^ 2 ≤ 0 := by
      by_contra h3; push Not at h3; nlinarith [mul_pos h3 hm]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have h3 : gz A ρ α = 0 := by
    rw [h2] at hn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith) (sq_nonneg _))
  rw [h2, h3] at ha
  simp at ha

theorem two_m1_num (α : ℝ) :
    2 * m1 ρ α * num A ρ α = gz A ρ α * dm1 ρ α - 4 * m1 ρ α * gt A ρ α * dm2 ρ α := by
  have := (h.m1_pos α).ne'
  unfold num
  field_simp
  ring

theorem num_identity (α : ℝ) :
    (2 * ρ α * cos α * gt A ρ α + sin α * gz A ρ α) * (2 * m1 ρ α * num A ρ α) = -((ρ α)^2 * (1 + cos α ^ 2) * nrm A ρ α) := by
  rw [h.two_m1_num α]
  have hT := h.tangent α
  unfold dm1 dm2 at hT ⊢
  unfold nrm
  linear_combination (gz A ρ α * (2 * ρ α * cos α) - 4 * m1 ρ α * gt A ρ α * sin α) * hT -
    (ρ α)^2 * (4 * m1 ρ α * gt A ρ α ^ 2 + gz A ρ α ^ 2) * sin_sq_add_cos_sq α

theorem num_neg (α : ℝ) : num A ρ α < 0 := by
  have ha := h.radial_pos α
  have hm := h.m1_pos α
  have hid := h.num_identity α
  have hρN := mul_pos (mul_pos (pow_pos (h.rad.pos α) 2)
    (show 0 < 1 + cos α ^ 2 by positivity)) (h.nrm_pos α)
  by_contra hn
  push Not at hn
  have : 0 ≤ (2 * ρ α * cos α * gt A ρ α + sin α * gz A ρ α) * (2 * m1 ρ α * num A ρ α) :=
    mul_nonneg ha.le (mul_nonneg (by linarith) hn)
  linarith

theorem wt_pos (α : ℝ) : 0 < wt A ρ α := by
  have hN := h.nrm_pos α
  unfold wt
  exact div_pos (mul_pos (neg_pos.2 (h.num_neg α)) (by linarith)) hN

theorem continuous_nrm : Continuous (nrm A ρ) :=
  ((continuous_const.mul h.continuous_m1).mul (h.continuous_gt.pow 2)).add (h.continuous_gz.pow 2)

theorem continuous_num : Continuous (num A ρ) :=
  ((h.continuous_gz.mul h.continuous_dm1).div (continuous_const.mul h.continuous_m1)
    fun α => mul_ne_zero two_ne_zero (h.m1_pos α).ne').sub
    ((continuous_const.mul h.continuous_gt).mul h.continuous_dm2)

theorem continuous_wt : Continuous (wt A ρ) :=
  (h.continuous_num.neg.mul (h.continuous_nrm.add continuous_const)).div h.continuous_nrm
    fun α => (h.nrm_pos α).ne'

theorem kappa_pos : 0 < kappa A ρ :=
  div_pos (prim_period_pos h.continuous_wt h.wt_pos) (by positivity)

/-! ### The reparametrization -/

theorem isReparam : IsReparam (ang A ρ) (shift A ρ) (ang' A ρ) (shift' A ρ) := by
  have hw := h.continuous_wt
  have hp := h.wt_periodic
  have hpos := h.wt_pos
  have hn := h.continuous_num
  have hnp := h.num_periodic
  have hA := contDiff_reparam hw hp hpos
  exact {
    contDiffA := hA
    contDiffg := (contDiff_const.mul contDiff_id).sub ((LevelChart.contDiff_prim' hn).comp hA)
    derivA := hasDerivAt_reparam hw hp hpos
    derivg := fun θ => by
      have h1 := (hasDerivAt_id θ).const_mul (beta A ρ)
      have h2 := (hasDerivAt_prim hn (ang A ρ θ)).comp θ (hasDerivAt_reparam hw hp hpos θ)
      refine (h1.sub h2).congr_deriv ?_
      simp only [shift', ang', ang]; ring
    addA := reparam_add_int_mul hw hp hpos
    injA := (reparam_strictMono hw hp hpos).injective
    surjA := fun α => ⟨thetaOf (wt A ρ) α, reparam_thetaOf hw hp hpos α⟩
    perg := fun θ => by
      simp only [shift, ang, reparam_add_period hw hp hpos, prim_add_period hn hnp, beta]
      field_simp
      ring }

theorem ang_kappa (θ : ℝ) : ang' A ρ θ * wt A ρ (ang A ρ θ) = kappa A ρ :=
  reparamDeriv_mul h.continuous_wt h.wt_periodic h.wt_pos θ

end Hyp
end
end QS.BinormalMixedRigidityWitness.Leaf
