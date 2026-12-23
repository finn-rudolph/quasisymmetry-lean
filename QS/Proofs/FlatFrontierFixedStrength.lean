module

public import QS.Proofs.FlatFrontierFixedStrainRows
import QS.Proofs.ZeroJoinHighTerms
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The strength derivative that supplies the small coefficient in
the tangential y equation. The identity only divides by b and rho. -/

public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {x : E3}
include hv

theorem strength_formula (hx : x ∈ d.regularSet) :
    ‖d.frame.star x‖ ^ 2 = d.frame.b x ^ 2 * (1 + d.frame.η x) := by
  obtain ⟨ht,hr,-⟩ := projections_star hv hx
  have he (v : E3) : inner ℝ v (d.frame.star x) =
      d.frame.b x * (inner ℝ v (d.frame.T x) +
        d.frame.pitch x * inner ℝ v (d.frame.R x)) := by
    rw [Meridian.star,Meridian.P,real_inner_smul_right,inner_add_right,real_inner_smul_right]
  rw [← real_inner_self_eq_norm_sq,he,ht,hr,η]
  ring

theorem strength_product (hx : x ∈ d.regularSet) :
    d.frame.ρ x * d.frame.ρ x * ‖d.frame.star x‖ ^ 2 =
      d.frame.ρ x * d.frame.ρ x * (d.frame.b x * d.frame.b x) +
        d.frame.A x * d.frame.A x := by
  rw [strength_formula hv hx,η,pitch,Meridian.L]
  have hb := (hv.regular.b_pos hx).ne'
  have hr := (hv.regular.rho_pos hx).ne'
  field_simp

theorem H_formula (hx : x ∈ d.regularSet) :
    d.Hcoef x = d.frame.ρ x * (d.frame.g x - d.frame.η x * d.frame.t x) := by
  let f := d.frame
  let F (z) := ‖f.star z‖ ^ 2
  have hr := hv.regular
  have he : f.ρ * f.ρ * F =ᶠ[𝓝 x] f.ρ * f.ρ * (f.b * f.b) + f.A * f.A :=
    (hr.isOpen.eventually_mem hx).mono (fun _ hz => strength_product hv hz)
  have hc : ContDiffOn ℝ ∞ F d.regularSet :=
    (hr.smooth_star.inner ℝ hr.smooth_star).congr (fun _ _ => (real_inner_self_eq_norm_sq _).symm)
  have hd := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (f.T x)
  have hρ := hr.diff hr.smooth_rho hx
  have hb := hr.diff hr.smooth_b hx
  have ha := hr.diff hr.smooth_A hx
  have hs := hr.diff hc hx
  rw [fderiv_mul (hρ.mul hρ) hs, fderiv_add ((hρ.mul hρ).mul (hb.mul hb)) (ha.mul ha),
    fderiv_mul (hρ.mul hρ) (hb.mul hb),fderiv_mul hρ hρ,fderiv_mul hb hb,
    fderiv_mul ha ha] at hd
  have ht := hr.TA hx
  rw [along] at ht
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply,f,F,ht,strength_formula hv hx] at hd
  have hb' := (hr.b_pos hx).ne'
  have hρ' := (hr.rho_pos hx).ne'
  rw [Hcoef,g,t]
  field_simp
  apply mul_left_cancel₀ hρ'
  linear_combination hd

theorem H_smooth : ContDiffOn ℝ ∞ d.Hcoef d.regularSet := by
  have hr := hv.regular
  exact (hr.smooth_rho.mul (hr.smooth_g.sub (hr.smooth_eta.mul hr.smooth_t))).congr
    (fun _ h => H_formula hv h)

theorem coupling (hx : x ∈ d.regularSet) :
    along d.frame.T d.frame.L x + d.frame.η x * d.frame.t x * d.frame.L x =
      (-d.frame.L x / d.frame.ρ x) * d.Hcoef x := by
  rw [High.TL hv.regular hx,H_formula hv hx]
  have hn := (hv.regular.rho_pos hx).ne'
  field_simp
  ring

end QS.FlatFixed
