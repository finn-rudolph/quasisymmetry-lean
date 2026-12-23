module

public import QS.Proofs.FlatFrontierFixedDerive
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Two derivatives of the exact source phase. Their only costs are the first and second powers of
the slope norm. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

theorem meridian_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {ψ m : ℝ} (hf : ContDiffAt ℝ ∞ f (ψ,m)) :
    HasDerivAt (fun z => f (ψ,z)) (dm f (ψ,m)) m :=
  ((hf.comp m (f := fun z => (ψ,z)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by simp)).hasDerivAt

noncomputable def factor (n : ℤ) (x : ℝ) : ℂ := -(Complex.I * n * (x : ℂ))

section Phase

variable {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    {θ γ : Plane → ℝ} (ht : Lift ε L θ) (hg : Lift ε L γ)

theorem factor_bound {f g : Plane → ℝ} (hL : 0 < L)
    (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g) (n : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ψ : ℝ, ψ ∈ Icc 0 ε → ∀ m,
      ‖factor n (phase f g r (ψ,m))‖ ≤ C * slopeNorm r := by
  obtain ⟨A,hA,hf⟩ := hf.bound hL
  obtain ⟨B,hB,hg⟩ := hg.bound hL
  refine ⟨(‖Complex.I * n‖+1)*(A+B),by positivity,?_⟩
  intro r ψ hx m
  have hr : ‖r‖ ≤ slopeNorm r := by
    rw [Real.norm_eq_abs,slopeNorm,Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
    linarith
  have he : ‖phase f g r (ψ,m)‖ ≤ (A+B)*slopeNorm r := by
    rw [phase,add_mul,mul_comm A]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul hr (hf ψ hx m) (norm_nonneg _) (slopeNorm_pos r).le
    · exact (hg ψ hx m).trans (le_mul_of_one_le_right hB.le (slopeNorm_one_le _))
  rw [factor,norm_neg,norm_mul,Complex.norm_real,mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right one_pos.le) he (norm_nonneg _) (by positivity)

include ht hg

theorem phase_m (r : ℝ) {ψ} (hx : ψ ∈ Icc 0 ε) (m) :
    dm (phase θ γ r) (ψ,m) = phase (dm θ) (dm γ) r (ψ,m) :=
  (((meridian_deriv (ht.smooth (ψ,m) hx)).const_mul r).sub
    (meridian_deriv (hg.smooth (ψ,m) hx))).deriv

include hε

theorem phase_mm (r : ℝ) {ψ} (hx : ψ ∈ Icc 0 ε) (m) :
    dm (dm (phase θ γ r)) (ψ,m) = phase (dm (dm θ)) (dm (dm γ)) r (ψ,m) := by
  have he := funext (phase_m ht hg r hx)
  change deriv (fun z => dm (phase θ γ r) (ψ,z)) m = _
  rw [he]
  exact phase_m (ht.partialM hε).lift (hg.partialM hε).lift r hx m

include hL

theorem phase_cost (n : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ψ : ℝ, ψ ∈ Icc 0 ε → ∀ m,
      let a := factor n (dm (phase θ γ r) (ψ,m))
      let b := factor n (dm (dm (phase θ γ r)) (ψ,m))
      ‖a‖ ≤ C * slopeNorm r ^ 2 ∧ ‖b+a*a‖ ≤ C * slopeNorm r ^ 2 := by
  obtain ⟨A,hA,ha⟩ := factor_bound hL (ht.partialM hε) (hg.partialM hε) n
  obtain ⟨B,hB,hb⟩ := factor_bound hL ((ht.partialM hε).lift.partialM hε)
    ((hg.partialM hε).lift.partialM hε) n
  refine ⟨A+(B+A^2),by positivity,fun r ψ hx m => ?_⟩
  dsimp only
  rw [phase_mm hε ht hg r hx m,phase_m ht hg r hx m]
  have hr : slopeNorm r ≤ slopeNorm r ^ 2 := le_self_pow₀ (slopeNorm_one_le r) (by decide)
  have he := ha r ψ hx m
  have hf := hb r ψ hx m
  constructor
  · exact he.trans (mul_le_mul (le_add_of_nonneg_right (by positivity)) hr
      (slopeNorm_pos r).le (by positivity))
  · apply (norm_add_le _ _).trans
    rw [norm_mul,← sq]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (sq_nonneg _))
    rw [add_mul,← mul_pow]
    exact add_le_add (hf.trans (mul_le_mul_of_nonneg_left hr hB.le))
      (pow_le_pow_left₀ (norm_nonneg _) he _)

end Phase

variable {d : FlatCollar} (hv : d.Valid)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv hG hk hθ

theorem sigma_derivatives {J : Set ℝ} {r ψ} (hJ : d.IsSlopeComponent ε k J r)
    (hψ : ψ ∈ J) (n : ℤ) (m : ℝ) :
    let a := factor n (dm (phase θ γ r) (ψ,m))
    let b := factor n (dm (dm (phase θ γ r)) (ψ,m))
    dm (d.sigmaMode G n) (ψ,m) = a*d.sigmaMode G n (ψ,m) ∧
    dm (dm (d.sigmaMode G n)) (ψ,m) = (b+a*a)*d.sigmaMode G n (ψ,m) := by
  have he (z) : dm (d.sigmaMode G n) (ψ,z) = factor n (dm (phase θ γ r) (ψ,z)) *
      d.sigmaMode G n (ψ,z) := phase_dm hv hG hk hθ hJ hψ hv.sigma_smooth hJ.sigma n z
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  have ha := meridian_deriv (((ht.phase_lift hg r).partialM hG.width).smooth
    (ψ,m) (hJ.mem_strip hψ))
  have hs : HasDerivAt (fun z => d.sigmaMode G n (ψ,z)) (dm (d.sigmaMode G n) (ψ,m)) m :=
    meridian_deriv ((pulled_period hv hG hv.sigma_smooth n).smooth (ψ,m) (hJ.mem_strip hψ))
  have H := ((ha.ofReal_comp.const_mul (Complex.I*n)).neg.mul hs).congr_of_eventuallyEq
    (Eventually.of_forall he)
  refine ⟨he m,H.deriv.trans ?_⟩
  rw [he m,Pi.neg_apply]
  unfold factor
  ring

end QS.FlatFixed
