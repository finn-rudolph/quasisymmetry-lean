module

public import QS.Proofs.CoreControlLevel
public import QS.Proofs.CoreExampleBoozer
public import QS.Proofs.FillingExampleReparam
public import QS.Proofs.FillingExampleChart
import QS.Proofs.FillingExampleBoozer
import QS.Proofs.FillingExampleSolid
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.RotationExampleOrbit
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! An equivariant chart with constant poloidal Boozer row on each level of a
star-shaped axisymmetric primitive (`Axi.exists_rotChart`).

Let `ρ` be the polar radius of the level `g = t` (`IsLevelRadius`) and write the meridian
point `m(α) = (1 + ρ cos α, ρ sin α)` in `(q, z)`, with `g_q, g_z` the partial derivatives of
`g` there and `N = 4 q g_q² + g_z² = |∇Ψ|²`. In the chart
`X(θ, φ) = frame (φ + G θ) √(m₁(a θ)) 0 (m₂(a θ))` the poloidal rows are
`B·X_θ = G' + a' μ(a θ)` and `∇Ψ·(B × X_θ)/|∇Ψ|² = G' - a' μ/N`, with
`μ = g_z m₁'/(2 m₁) - 2 g_q m₂'` (`LevelChart.num`). Tangency `g_q m₁' + g_z m₂' = 0` gives
`(cos α g_q + sin α g_z) · 2 m₁ μ = -ρ N`, so `μ < 0` by `IsStar`. The meridian runs with the
positive weight `w = -μ (N + 1)/N` (`a = reparam w`) and the azimuth is shifted by
`G θ = β θ - ∫₀^{a θ} μ`, `β` the mean of `μ`; then the rows are `β` and `β + κ`, `κ` the mean
of `w`. The toroidal row `(1, 1)` (`Axi.boozer_toroidal`) and `κ > 0` make the chart an
immersion. -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample RotationExample
open scoped ContDiff

noncomputable section

namespace LevelChart

variable (A : Axi) (ρ : ℝ → ℝ)

/-- The meridian point `q = R²`. -/
def m1 (α : ℝ) : ℝ := 1 + ρ α * cos α
/-- The meridian point `z`. -/
def m2 (α : ℝ) : ℝ := ρ α * sin α
def dm1 (α : ℝ) : ℝ := deriv ρ α * cos α - ρ α * sin α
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
  rad : IsLevelRadius A r t ρ
  r_sq : r ^ 2 < 1
  star : A.IsStar r

variable {A ρ} {r t : ℝ}

theorem contDiff_prim' {f : ℝ → ℝ} (hf : Continuous f) : ContDiff ℝ 1 (prim f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_prim hf x).differentiableAt, ?_⟩
  have : deriv (prim f) = f := funext fun x => (hasDerivAt_prim hf x).deriv
  rw [this]; exact hf

theorem hasDerivAt_g_comp (hA : A.Good) {f h : ℝ → ℝ} {f' h' α : ℝ} (hf : HasDerivAt f f' α)
    (hh : HasDerivAt h h' α) (hpos : 0 < f α) :
    HasDerivAt (fun α => A.g (f α) (h α)) (f' * A.Pv (f α) (h α) + h' * A.Zv (f α) (h α)) α := by
  obtain ⟨h0, h1, h2, h3⟩ := hA.c_deriv _ hpos
  have e0 := h0.comp α hf
  have e1 := (h1.comp α hf).mul (hh.pow 2)
  have e2 := (h2.comp α hf).mul (hh.pow 4)
  have e3 := (h3.comp α hf).mul (hh.pow 6)
  refine (((e0.add e1).add e2).add e3).congr_deriv ?_
  simp only [Axi.Pv, Axi.Zv, Function.comp_def]
  norm_num
  ring

theorem field_frame (A : Axi) {ψ R Z : ℝ} (hR : 0 < R) :
    A.field (frame ψ R 0 Z) = frame ψ (A.Zv (R ^ 2) Z / R) (1 / R) (-2 * A.Pv (R ^ 2) Z) := by
  have hq : q (frame ψ R 0 Z) = R ^ 2 := by rw [q_frame]; ring
  have hz : (frame ψ R 0 Z) 2 = Z := frame_apply2 _ _ _ _
  have h0 : (frame ψ R 0 Z) 0 = R * cos ψ := by rw [frame_apply0]; ring
  have h1 : (frame ψ R 0 Z) 1 = R * sin ψ := by rw [frame_apply1]; ring
  have hP : A.P (frame ψ R 0 Z) = A.Pv (R ^ 2) Z := by
    rw [Axi.P_eq_Pv, add_sub_cancel, hq, hz]
  have hZ : A.Z (frame ψ R 0 Z) = A.Zv (R ^ 2) Z := by
    rw [Axi.Z_eq_Zv, add_sub_cancel, hq, hz]
  have hR' := hR.ne'
  unfold Axi.field
  rw [hP, hZ, hq, h0, h1]
  apply ext3
  · simp only [fin3_apply0, frame_apply0]; field_simp
  · simp only [fin3_apply1, frame_apply1]; field_simp
  · simp only [fin3_apply2, frame_apply2]

theorem gradient_frame (hA : A.Good) {ψ R Z : ℝ} (hR : 0 < R) :
    gradient A.psi (frame ψ R 0 Z) = frame ψ (2 * R * A.Pv (R ^ 2) Z) 0 (A.Zv (R ^ 2) Z) := by
  have hq : q (frame ψ R 0 Z) = R ^ 2 := by rw [q_frame]; ring
  have hz : (frame ψ R 0 Z) 2 = Z := frame_apply2 _ _ _ _
  have h0 : (frame ψ R 0 Z) 0 = R * cos ψ := by rw [frame_apply0]; ring
  have h1 : (frame ψ R 0 Z) 1 = R * sin ψ := by rw [frame_apply1]; ring
  have hP : A.P (frame ψ R 0 Z) = A.Pv (R ^ 2) Z := by
    rw [Axi.P_eq_Pv, add_sub_cancel, hq, hz]
  have hZ : A.Z (frame ψ R 0 Z) = A.Zv (R ^ 2) Z := by
    rw [Axi.Z_eq_Zv, add_sub_cancel, hq, hz]
  rw [Axi.gradient_psi hA (by rw [hq]; positivity), hP, hZ, h0, h1]
  apply ext3
  · simp only [fin3_apply0, frame_apply0]; ring
  · simp only [fin3_apply1, frame_apply1]; ring
  · simp only [fin3_apply2, frame_apply2]

namespace Hyp

variable (h : Hyp A r t ρ)
include h

theorem r_pos : 0 < r := lt_trans (h.rad.pos 0) (h.rad.lt 0)

theorem m1_pos (α : ℝ) : 0 < m1 ρ α :=
  Axi.one_add_mul_cos_pos h.r_sq (h.rad.pos α).le (h.rad.lt α).le

theorem hasDerivAt_rho (α : ℝ) : HasDerivAt ρ (deriv ρ α) α :=
  ((h.rad.smooth.differentiable (by simp)) α).hasDerivAt

theorem continuous_deriv_rho : Continuous (deriv ρ) := h.rad.smooth.continuous_deriv (by simp)

theorem deriv_rho_periodic : Function.Periodic (deriv ρ) (2 * π) := fun α => by
  rw [← deriv_comp_add_const]
  congr 1
  funext x; exact h.rad.periodic x

theorem hasDerivAt_m1 (α : ℝ) : HasDerivAt (m1 ρ) (dm1 ρ α) α := by
  have := ((h.hasDerivAt_rho α).mul (hasDerivAt_cos α)).const_add 1
  refine this.congr_deriv ?_
  simp only [dm1]; ring

theorem hasDerivAt_m2 (α : ℝ) : HasDerivAt (m2 ρ) (dm2 ρ α) α := by
  have := (h.hasDerivAt_rho α).mul (hasDerivAt_sin α)
  refine this.congr_deriv ?_
  simp only [dm2]

theorem hasDerivAt_R (α : ℝ) :
    HasDerivAt (fun α => √(m1 ρ α)) (dm1 ρ α / (2 * √(m1 ρ α))) α :=
  (h.hasDerivAt_m1 α).sqrt (h.m1_pos α).ne'

theorem contDiff_rho1 : ContDiff ℝ 1 ρ := h.rad.smooth.of_le (by simp)

theorem contDiff_m1 : ContDiff ℝ 1 (m1 ρ) := contDiff_const.add (h.contDiff_rho1.mul contDiff_cos)

theorem contDiff_m2 : ContDiff ℝ 1 (m2 ρ) := h.contDiff_rho1.mul contDiff_sin

theorem contDiff_R : ContDiff ℝ 1 (fun α => √(m1 ρ α)) :=
  h.contDiff_m1.sqrt fun α => (h.m1_pos α).ne'

theorem continuous_m1 : Continuous (m1 ρ) := h.contDiff_m1.continuous

theorem continuous_m2 : Continuous (m2 ρ) := h.contDiff_m2.continuous

theorem continuous_dm1 : Continuous (dm1 ρ) :=
  (h.continuous_deriv_rho.mul continuous_cos).sub (h.rad.smooth.continuous.mul continuous_sin)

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
  have hd := hasDerivAt_g_comp h.good (h.hasDerivAt_m1 α) (h.hasDerivAt_m2 α) (h.m1_pos α)
  have hc : (fun α => A.g (m1 ρ α) (m2 ρ α)) = fun _ => t := funext fun α => h.rad.level α
  rw [hc] at hd
  have := hd.unique (hasDerivAt_const α t)
  simp only [gt, gz]; linarith

theorem radial_pos (α : ℝ) : 0 < cos α * gt A ρ α + sin α * gz A ρ α := by
  have hρ0 := h.rad.pos α
  have hsq : (ρ α * cos α) ^ 2 + (ρ α * sin α) ^ 2 = ρ α ^ 2 := by
    linear_combination ρ α ^ 2 * sin_sq_add_cos_sq α
  have hs := h.star (ρ α * cos α) (ρ α * sin α) (by rw [hsq]; exact pow_pos hρ0 2)
    (by rw [hsq]; exact pow_le_pow_left₀ hρ0.le (h.rad.lt α).le 2)
  have : 0 < ρ α * (cos α * gt A ρ α + sin α * gz A ρ α) := by
    simp only [gt, gz, m1, m2]; linarith
  exact pos_of_mul_pos_right this hρ0.le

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
    (cos α * gt A ρ α + sin α * gz A ρ α) * (2 * m1 ρ α * num A ρ α) = -(ρ α * nrm A ρ α) := by
  rw [h.two_m1_num α]
  have hT := h.tangent α
  unfold dm1 dm2 at hT ⊢
  unfold nrm
  linear_combination (gz A ρ α * cos α - 4 * m1 ρ α * gt A ρ α * sin α) * hT -
    ρ α * (4 * m1 ρ α * gt A ρ α ^ 2 + gz A ρ α ^ 2) * sin_sq_add_cos_sq α

theorem num_neg (α : ℝ) : num A ρ α < 0 := by
  have ha := h.radial_pos α
  have hm := h.m1_pos α
  have hid := h.num_identity α
  have hρN := mul_pos (h.rad.pos α) (h.nrm_pos α)
  by_contra hn
  push Not at hn
  have : 0 ≤ (cos α * gt A ρ α + sin α * gz A ρ α) * (2 * m1 ρ α * num A ρ α) :=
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
    contDiffg := (contDiff_const.mul contDiff_id).sub ((contDiff_prim' hn).comp hA)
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

/-! ### The chart -/

theorem contDiff_chart : ContDiff ℝ 1 (chart A ρ) := by
  have hrep := h.isReparam
  have hA : ContDiff ℝ 1 fun u : ℝ × ℝ => ang A ρ u.1 := hrep.contDiffA.comp contDiff_fst
  have hψ : ContDiff ℝ 1 fun u : ℝ × ℝ => u.2 + shift A ρ u.1 :=
    contDiff_snd.add (hrep.contDiffg.comp contDiff_fst)
  have hP : ContDiff ℝ 1 fun u : ℝ × ℝ => √(m1 ρ (ang A ρ u.1)) := h.contDiff_R.comp hA
  have hZ : ContDiff ℝ 1 fun u : ℝ × ℝ => m2 ρ (ang A ρ u.1) := h.contDiff_m2.comp hA
  have hc : ContDiff ℝ 1 fun u : ℝ × ℝ => cos (u.2 + shift A ρ u.1) := contDiff_cos.comp hψ
  have hs : ContDiff ℝ 1 fun u : ℝ × ℝ => sin (u.2 + shift A ρ u.1) := contDiff_sin.comp hψ
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [chart, frame]; simpa using hP.mul hc
  · simp only [chart, frame]; simpa using hP.mul hs
  · simp only [chart, frame]; simpa using hZ

theorem hasDerivAt_chart_fst (θ φ : ℝ) :
    HasDerivAt (fun θ => chart A ρ (θ, φ))
      (frame (φ + shift A ρ θ) (dm1 ρ (ang A ρ θ) / (2 * √(m1 ρ (ang A ρ θ))) * ang' A ρ θ)
        (√(m1 ρ (ang A ρ θ)) * shift' A ρ θ) (dm2 ρ (ang A ρ θ) * ang' A ρ θ)) θ := by
  have hrep := h.isReparam
  have hR := (h.hasDerivAt_R (ang A ρ θ)).comp θ (hrep.derivA θ)
  have hZ := (h.hasDerivAt_m2 (ang A ρ θ)).comp θ (hrep.derivA θ)
  have hψ := (hrep.derivg θ).const_add φ
  exact hasDerivAt_frame hψ hR hZ

omit h in
theorem hasDerivAt_chart_snd (θ φ : ℝ) :
    HasDerivAt (fun φ => chart A ρ (θ, φ))
      (frame (φ + shift A ρ θ) 0 (√(m1 ρ (ang A ρ θ))) 0) φ := by
  have hψ := (hasDerivAt_id φ).add_const (shift A ρ θ)
  have := hasDerivAt_frame hψ (hasDerivAt_const φ (√(m1 ρ (ang A ρ θ))))
    (hasDerivAt_const φ (m2 ρ (ang A ρ θ)))
  simp only [mul_one] at this
  exact this

theorem fderiv_chart_fst (u : ℝ × ℝ) :
    fderiv ℝ (chart A ρ) u (1, 0) =
      frame (u.2 + shift A ρ u.1)
        (dm1 ρ (ang A ρ u.1) / (2 * √(m1 ρ (ang A ρ u.1))) * ang' A ρ u.1)
        (√(m1 ρ (ang A ρ u.1)) * shift' A ρ u.1) (dm2 ρ (ang A ρ u.1) * ang' A ρ u.1) := by
  rw [fderiv_prod_fst ((h.contDiff_chart).differentiable one_ne_zero u)]
  exact (h.hasDerivAt_chart_fst u.1 u.2).deriv

theorem fderiv_chart_snd (u : ℝ × ℝ) :
    fderiv ℝ (chart A ρ) u (0, 1) = frame (u.2 + shift A ρ u.1) 0 (√(m1 ρ (ang A ρ u.1))) 0 := by
  rw [fderiv_prod_snd ((h.contDiff_chart).differentiable one_ne_zero u)]
  exact (hasDerivAt_chart_snd u.1 u.2).deriv

theorem orbit : HasAngularOrbit (rotatePoint 0 north) (cross north) (chart A ρ) 1 0 1 := by
  have hk : (1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by simp
  show ∀ u : ℝ × ℝ, cross north (chart A ρ u) =
      fderiv ℝ (chart A ρ) u ((1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ))) ∧
      ∀ v : ℝ, rotatePoint 0 north v (chart A ρ u) =
        chart A ρ (u + v • ((1 : ℝ) • (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ))))
  intro u
  rw [hk]
  refine ⟨?_, fun v => ?_⟩
  · rw [h.fderiv_chart_snd u, chart, cross_north_frame, neg_zero]
  · simp only [chart, rot_frame, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_zero,
      add_zero, mul_one]
    congr 1; ring

theorem q_chart (u : ℝ × ℝ) : q (chart A ρ u) = m1 ρ (ang A ρ u.1) := by
  rw [chart, q_frame, Real.sq_sqrt (h.m1_pos _).le]; ring

omit h in
theorem chart_apply2 (u : ℝ × ℝ) : chart A ρ u 2 = m2 ρ (ang A ρ u.1) := by
  rw [chart, frame_apply2]

theorem chart_mem_leaf {b : ℝ} (hb : t < b) (u : ℝ × ℝ) :
    chart A ρ u ∈ leaf (A.starSolid r b \ Γ) A.psi t := by
  have hm := h.m1_pos (ang A ρ u.1)
  have hq := h.q_chart u
  have hz := chart_apply2 (A := A) (ρ := ρ) u
  have hpsi : A.psi (chart A ρ u) = t := by
    rw [Axi.psi_eq_g, add_sub_cancel, hq, hz]; exact h.rad.level _
  have hρ0 := h.rad.pos (ang A ρ u.1)
  have hρr := h.rad.lt (ang A ρ u.1)
  have hdisk : (q (chart A ρ u) - 1) ^ 2 + chart A ρ u 2 ^ 2 = ρ (ang A ρ u.1) ^ 2 := by
    rw [hq, hz]; simp only [m1, m2]
    linear_combination ρ (ang A ρ u.1) ^ 2 * sin_sq_add_cos_sq (ang A ρ u.1)
  refine ⟨⟨⟨by rw [hq]; exact hm, by rw [hdisk]; exact pow_lt_pow_left₀ hρr hρ0.le two_ne_zero,
    by rw [hpsi]; exact hb⟩, fun hΓ => ?_⟩, hpsi⟩
  have e1 : q (chart A ρ u) = 1 := hΓ.1
  have e2 : chart A ρ u 2 = 0 := hΓ.2
  have : ρ (ang A ρ u.1) ^ 2 = 0 := by rw [← hdisk, e1, e2]; ring
  exact absurd (pow_eq_zero_iff two_ne_zero |>.1 this) hρ0.ne'

theorem range_chart {b : ℝ} (hb : t < b) :
    Set.range (chart A ρ) = leaf (A.starSolid r b \ Γ) A.psi t := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact h.chart_mem_leaf hb u
  · rintro x ⟨⟨⟨hq, hd, -⟩, hΓ⟩, hxt⟩
    have hpos := Axi.sq_ne_zero_of_not_Γ hΓ
    obtain ⟨β, hβ0, hβ1⟩ := exists_polar hpos.ne'
    have hd0 : 0 < √((q x - 1) ^ 2 + x 2 ^ 2) := Real.sqrt_pos.2 hpos
    have hdr : √((q x - 1) ^ 2 + x 2 ^ 2) < r := (Real.sqrt_lt' h.r_pos).2 hd
    have hg : A.g (1 + √((q x - 1) ^ 2 + x 2 ^ 2) * cos β)
        (√((q x - 1) ^ 2 + x 2 ^ 2) * sin β) = t := by
      rw [← hβ0, ← hβ1, add_sub_cancel]; exact hxt
    have hρβ := h.rad.unique β _ hd0 hdr hg
    have hxx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hq.ne'
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_polar hxx
    have hsq : √(x 0 ^ 2 + x 1 ^ 2) = √(q x) := rfl
    rw [hsq] at hψ0 hψ1
    have hw := h.continuous_wt
    have hp := h.wt_periodic
    have hwp := h.wt_pos
    set θ := thetaOf (wt A ρ) β with hθdef
    have hθ : ang A ρ θ = β := reparam_thetaOf hw hp hwp β
    have hm1 : m1 ρ β = q x := by simp only [m1]; rw [← hρβ, ← hβ0]; ring
    have hm2 : m2 ρ β = x 2 := by simp only [m2]; rw [← hρβ, ← hβ1]
    refine ⟨(θ, ψ - shift A ρ θ), ?_⟩
    simp only [chart, hθ, hm1, hm2, sub_add_cancel]
    apply ext3
    · rw [frame_apply0, hψ0]; ring_nf
    · rw [frame_apply1, hψ1]; ring_nf
    · rw [frame_apply2]

theorem chart_eq_iff (u v : ℝ × ℝ) :
    chart A ρ u = chart A ρ v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2 := by
  have hrep := h.isReparam
  constructor
  · intro huv
    have hq := congrArg q huv
    rw [h.q_chart, h.q_chart] at hq
    have h2 := congrArg (fun x : E3 => x 2) huv
    simp only [chart_apply2] at h2
    have h0 := congrArg (fun x : E3 => x 0) huv
    have h1 := congrArg (fun x : E3 => x 1) huv
    simp only [chart, frame_apply0, frame_apply1, zero_mul, sub_zero, add_zero] at h0 h1
    have hc : ρ (ang A ρ u.1) * cos (ang A ρ u.1) = ρ (ang A ρ v.1) * cos (ang A ρ v.1) := by
      simp only [m1] at hq; linarith
    have hs : ρ (ang A ρ u.1) * sin (ang A ρ u.1) = ρ (ang A ρ v.1) * sin (ang A ρ v.1) := h2
    have hpu := h.rad.pos (ang A ρ u.1)
    have hpv := h.rad.pos (ang A ρ v.1)
    have hρ : ρ (ang A ρ u.1) = ρ (ang A ρ v.1) := by
      have e : ρ (ang A ρ u.1) ^ 2 = ρ (ang A ρ v.1) ^ 2 := by
        have e1 := sin_sq_add_cos_sq (ang A ρ u.1)
        have e2 := sin_sq_add_cos_sq (ang A ρ v.1)
        have : (ρ (ang A ρ u.1) * cos (ang A ρ u.1)) ^ 2 + (ρ (ang A ρ u.1) * sin (ang A ρ u.1)) ^ 2 =
            (ρ (ang A ρ v.1) * cos (ang A ρ v.1)) ^ 2 + (ρ (ang A ρ v.1) * sin (ang A ρ v.1)) ^ 2 := by
          rw [hc, hs]
        linear_combination this - ρ (ang A ρ u.1) ^ 2 * e1 + ρ (ang A ρ v.1) ^ 2 * e2
      exact (pow_left_inj₀ hpu.le hpv.le two_ne_zero).1 e
    have hcos : cos (ang A ρ u.1) = cos (ang A ρ v.1) :=
      mul_left_cancel₀ hpu.ne' (by rw [hc, hρ])
    have hsin : sin (ang A ρ u.1) = sin (ang A ρ v.1) :=
      mul_left_cancel₀ hpu.ne' (by rw [hs, hρ])
    have hθ : SameAngle u.1 v.1 := hrep.sameAngle_iff.1 (sameAngle_of_cos_sin hcos hsin)
    refine ⟨hθ, ?_⟩
    have hg := hrep.g_eq_of_sameAngle hθ
    have hR : √(m1 ρ (ang A ρ u.1)) = √(m1 ρ (ang A ρ v.1)) := by rw [hq]
    rw [hR, hg] at h0 h1
    have hP := (Real.sqrt_pos.2 (h.m1_pos (ang A ρ v.1))).ne'
    have hc' := mul_left_cancel₀ hP h0
    have hs' := mul_left_cancel₀ hP h1
    obtain ⟨k, hk⟩ := sameAngle_of_cos_sin hc' hs'
    exact ⟨k, by linarith⟩
  · rintro ⟨hθ, hφ⟩
    have hA := hrep.sameAngle_iff.2 hθ
    have hg := hrep.g_eq_of_sameAngle hθ
    have hψ : SameAngle (u.2 + shift A ρ u.1) (v.2 + shift A ρ v.1) := by
      obtain ⟨k, hk⟩ := hφ; exact ⟨k, by rw [hg]; linarith⟩
    have hc := cos_eq_of_sameAngle hA
    have hs := sin_eq_of_sameAngle hA
    have hcψ := cos_eq_of_sameAngle hψ
    have hsψ := sin_eq_of_sameAngle hψ
    have hρ' : ρ (ang A ρ u.1) = ρ (ang A ρ v.1) := by
      obtain ⟨k, hk⟩ := hA
      rw [show ang A ρ u.1 = ang A ρ v.1 + k * (2 * π) by linarith]
      exact (h.rad.periodic.int_mul k) _
    have hm1 : m1 ρ (ang A ρ u.1) = m1 ρ (ang A ρ v.1) := by simp only [m1, hρ', hc]
    have hm2 : m2 ρ (ang A ρ u.1) = m2 ρ (ang A ρ v.1) := by simp only [m2, hρ', hs]
    simp only [chart, frame, hm1, hm2, hcψ, hsψ]

/-! ### The field and the Boozer rows -/

theorem q_pos_chart (u : ℝ × ℝ) : 0 < q (chart A ρ u) := by
  rw [h.q_chart]; exact h.m1_pos _

theorem gradient_chart (u : ℝ × ℝ) :
    gradient A.psi (chart A ρ u) = frame (u.2 + shift A ρ u.1)
      (2 * √(m1 ρ (ang A ρ u.1)) * gt A ρ (ang A ρ u.1)) 0 (gz A ρ (ang A ρ u.1)) := by
  have hm := h.m1_pos (ang A ρ u.1)
  rw [chart, gradient_frame h.good (Real.sqrt_pos.2 hm), Real.sq_sqrt hm.le]
  rfl

theorem field_chart (u : ℝ × ℝ) :
    rankOneField A.psi (chart A ρ u) = frame (u.2 + shift A ρ u.1)
      (gz A ρ (ang A ρ u.1) / √(m1 ρ (ang A ρ u.1))) (1 / √(m1 ρ (ang A ρ u.1)))
      (-2 * gt A ρ (ang A ρ u.1)) := by
  have hm := h.m1_pos (ang A ρ u.1)
  rw [Axi.rankOneField_eq h.good (h.q_pos_chart u), chart, field_frame A (Real.sqrt_pos.2 hm),
    Real.sq_sqrt hm.le]
  rfl

theorem gradient_chart_ne (u : ℝ × ℝ) : gradient A.psi (chart A ρ u) ≠ 0 := by
  rw [h.gradient_chart]
  apply frame_ne_zero
  have hm := h.m1_pos (ang A ρ u.1)
  have hN := h.nrm_pos (ang A ρ u.1)
  have e : (2 * √(m1 ρ (ang A ρ u.1)) * gt A ρ (ang A ρ u.1)) ^ 2 + 0 ^ 2 +
      gz A ρ (ang A ρ u.1) ^ 2 = nrm A ρ (ang A ρ u.1) := by
    rw [nrm, mul_pow, mul_pow, Real.sq_sqrt hm.le]; ring
  rw [e]; exact hN.ne'

/-- **The poloidal Boozer row** `(β, β + κ)`. -/
theorem boozer_fst :
    HasBoozerCoefficients (rankOneField A.psi) A.psi (chart A ρ) (1, 0) (beta A ρ)
      (beta A ρ + kappa A ρ) := by
  intro u
  dsimp only
  rw [h.fderiv_chart_fst u, h.field_chart u, h.gradient_chart u]
  have hm := h.m1_pos (ang A ρ u.1)
  have hR : 0 < √(m1 ρ (ang A ρ u.1)) := Real.sqrt_pos.2 hm
  have hR2 : √(m1 ρ (ang A ρ u.1)) ^ 2 = m1 ρ (ang A ρ u.1) := Real.sq_sqrt hm.le
  have hN := h.nrm_pos (ang A ρ u.1)
  have hκ := h.ang_kappa u.1
  set α := ang A ρ u.1 with hα
  set R := √(m1 ρ α) with hRdef
  have hR' := hR.ne'
  refine ⟨?_, ?_⟩
  · rw [inner_frame]
    simp only [shift', num, ← hα]
    rw [← hR2]
    field_simp
    ring
  · rw [cross_frame, inner_frame, norm_sq_frame]
    have e : (2 * R * gt A ρ α) ^ 2 + 0 ^ 2 + gz A ρ α ^ 2 = nrm A ρ α := by
      rw [nrm, mul_pow, mul_pow, hR2]; ring
    have hN2 := hN.ne'
    have hkN : kappa A ρ * nrm A ρ α = -(ang' A ρ u.1 * num A ρ α * (nrm A ρ α + 1)) := by
      rw [← hκ]; unfold wt; field_simp
    rw [e, div_eq_iff hN2, add_mul, hkN]
    simp only [shift', num, nrm, ← hα]
    rw [← hR2]
    field_simp
    ring

/-- **The chart of the level.** -/
theorem isRotChart {b : ℝ} (hb : t < b) :
    A.IsRotChart (leaf (A.starSolid r b \ Γ) A.psi t) (chart A ρ) where
  contDiff := h.contDiff_chart
  range_eq := h.range_chart hb
  fibers := h.chart_eq_iff
  immersion := injective_of_boozer h.boozer_fst
    (Axi.boozer_toroidal h.good h.orbit h.q_pos_chart h.gradient_chart_ne)
    (by have := h.kappa_pos; intro h0; linarith)
  orbit := h.orbit
  poloidal := ⟨_, _, h.boozer_fst⟩

end Hyp

end LevelChart

/-- **Equivariant leaf charts.** Every level `0 < t < b` of the star-shaped solid carries an
equivariant chart with constant poloidal Boozer row. -/
theorem Axi.exists_rotChart {A : Axi} {r b : ℝ} (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r)
    (hr : r ^ 2 < 1) (hstar : A.IsStar r) (hbd : A.IsBoundary r b) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 b) : ∃ X : ℝ × ℝ → E3, A.IsRotChart (leaf (A.starSolid r b \ Γ) A.psi t) X :=
  ⟨_, LevelChart.Hyp.isRotChart
    ⟨hA, Axi.isLevelRadius hA hc0 hr0 hr hstar hbd ht, hr, hstar⟩ ht.2⟩

end

end QS.CoreExample
