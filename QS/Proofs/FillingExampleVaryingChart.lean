module

public import QS.Proofs.FillingExampleVarying
public import QS.Proofs.FillingExampleResonantChart
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The joint chart of the varying-pressure field on each level. The meridian runs
with weight `(1 + D)/ρ³`, where `D = |∇s|²` on the meridian, and the azimuth is shifted by
`g θ = β θ - ∫₀^{A θ} b_α`, so that both rows become constant. -/

@[expose] public section

namespace QS.FillingExample

open Real

noncomputable section

variable {r : ℝ}

/-- `|∇s|²` along the meridian. -/
def gdenom (r α : ℝ) : ℝ :=
  (rho r α * (4 * (rho r α ^ 2 - 1) + 2 * zeta r α ^ 2)) ^ 2 + (2 * rho r α ^ 2 * zeta r α) ^ 2

/-- The `b` row of the varying field along the meridian angle. -/
def varNum (r α : ℝ) : ℝ := -gdenom r α / (4 * rho r α ^ 3)

/-- The meridian weight of the varying field. -/
def varWeight (r α : ℝ) : ℝ := (1 + gdenom r α) / rho r α ^ 3

/-- The mean of `varNum` over a period. -/
def varBeta (r : ℝ) : ℝ := prim (varNum r) (2 * π) / (2 * π)

def varA (r : ℝ) : ℝ → ℝ := reparam (varWeight r)
def varA' (r : ℝ) : ℝ → ℝ := reparamDeriv (varWeight r)

/-- The azimuthal shift. -/
def varG (r θ : ℝ) : ℝ := varBeta r * θ - prim (varNum r) (varA r θ)
def varG' (r θ : ℝ) : ℝ := varBeta r - varNum r (varA r θ) * varA' r θ

/-- The varying chart on the level `s = r²`. -/
def varChart (r : ℝ) : ℝ × ℝ → E3 := chart r (varA r) (varG r)

def varKappa (r : ℝ) : ℝ := prim (varWeight r) (2 * π) / (2 * π)

section

set_option linter.unusedSectionVars false

variable (hr0 : 0 ≤ r) (hr1 : r < 1)
include hr0 hr1

theorem continuous_gdenom : Continuous (gdenom r) := by
  have h1 := continuous_rho hr0 hr1
  have h2 := continuous_zeta hr0 hr1
  unfold gdenom; fun_prop

theorem gdenom_periodic : Function.Periodic (gdenom r) (2 * π) := fun α => by
  simp only [gdenom, rho_periodic (r := r) α, zeta_periodic (r := r) α]

theorem continuous_varNum : Continuous (varNum r) := by
  unfold varNum
  exact (continuous_gdenom hr0 hr1).neg.div (continuous_const.mul ((continuous_rho hr0 hr1).pow 3))
    fun α => by have := rho_pos hr0 hr1 α; positivity

theorem varNum_periodic : Function.Periodic (varNum r) (2 * π) := fun α => by
  simp only [varNum, gdenom_periodic hr0 hr1 α, rho_periodic (r := r) α]

theorem continuous_varWeight : Continuous (varWeight r) := by
  unfold varWeight
  exact (continuous_const.add (continuous_gdenom hr0 hr1)).div ((continuous_rho hr0 hr1).pow 3)
    fun α => by have := rho_pos hr0 hr1 α; positivity

theorem varWeight_periodic : Function.Periodic (varWeight r) (2 * π) := fun α => by
  simp only [varWeight, gdenom_periodic hr0 hr1 α, rho_periodic (r := r) α]

theorem varWeight_pos (α : ℝ) : 0 < varWeight r α := by
  unfold varWeight gdenom
  have := rho_pos hr0 hr1 α
  positivity

theorem contDiff_prim {f : ℝ → ℝ} (hf : Continuous f) : ContDiff ℝ 1 (prim f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_prim hf x).differentiableAt, ?_⟩
  have : deriv (prim f) = f := funext fun x => (hasDerivAt_prim hf x).deriv
  rw [this]; exact hf

theorem isReparam_var : IsReparam (varA r) (varG r) (varA' r) (varG' r) := by
  have hw := continuous_varWeight hr0 hr1
  have hp := varWeight_periodic hr0 hr1
  have hpos := varWeight_pos hr0 hr1
  have hn := continuous_varNum hr0 hr1
  have hnp := varNum_periodic hr0 hr1
  have hA := contDiff_reparam hw hp hpos
  exact {
    contDiffA := hA
    contDiffg := (contDiff_const.mul contDiff_id).sub ((contDiff_prim hr0 hr1 hn).comp hA)
    derivA := hasDerivAt_reparam hw hp hpos
    derivg := fun θ => by
      have h1 := (hasDerivAt_id θ).const_mul (varBeta r)
      have h2 := (hasDerivAt_prim hn (varA r θ)).comp θ (hasDerivAt_reparam hw hp hpos θ)
      refine (h1.sub h2).congr_deriv ?_
      simp only [varG', varA', varA]; ring
    addA := reparam_add_int_mul hw hp hpos
    injA := (reparam_strictMono hw hp hpos).injective
    surjA := fun α => ⟨thetaOf (varWeight r) α, reparam_thetaOf hw hp hpos α⟩
    perg := fun θ => by
      simp only [varG, varA, reparam_add_period hw hp hpos, prim_add_period hn hnp, varBeta]
      field_simp
      ring }

end

theorem varKappa_pos (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < varKappa r := by
  unfold varKappa
  exact div_pos (prim_period_pos (continuous_varWeight hr0 hr1) (varWeight_pos hr0 hr1))
    (by positivity)

theorem varChart_apply (u : ℝ × ℝ) :
    varChart r u = frame (u.2 + varG r u.1) (rho r (varA r u.1)) 0 (zeta r (varA r u.1)) := rfl

theorem boozer_var_fst (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasBoozerCoefficients varying s (varChart r) (1, 0) (varBeta r)
      (-(varKappa r) / 4 - varBeta r) := by
  have hr1' : r < 1 := by linarith
  have hw := continuous_varWeight hr0.le hr1'
  have hp := varWeight_periodic hr0.le hr1'
  have hpos := varWeight_pos hr0.le hr1'
  intro u
  dsimp only
  rw [show fderiv ℝ (varChart r) u (1, 0) = _ from
    fderiv_chart_fst hr0.le hr1' (isReparam_var hr0.le hr1') u, varChart_apply]
  set a := varA r u.1
  set A' := varA' r u.1
  set P := rho r a
  set Z := zeta r a
  have hP : 0 < P := rho_pos hr0.le hr1' a
  rw [varying_frame hP.ne']
  have hnum := meridian_numerator hr0.le hr1' a
  have hden := gradient_norm_ne_zero hr0 hr1 a
  have hPP : P⁻¹ * P = 1 := inv_mul_cancel₀ hP.ne'
  have hg : varG' r u.1 = varBeta r - -((P * (4 * (P ^ 2 - 1) + 2 * Z ^ 2)) ^ 2 +
      (2 * P ^ 2 * Z) ^ 2) / (4 * P ^ 3) * A' := rfl
  have hκ : A' * ((1 + ((P * (4 * (P ^ 2 - 1) + 2 * Z ^ 2)) ^ 2 + (2 * P ^ 2 * Z) ^ 2)) /
      P ^ 3) = varKappa r := reparamDeriv_mul hw hp hpos u.1
  refine ⟨?_, ?_⟩
  · rw [inner_frame]
    linear_combination A' * hnum + varG' r u.1 * hPP + hg
  · rw [c_row_frame, div_eq_iff hden, ← hκ]
    have hPP' : P * P⁻¹ = 1 := mul_inv_cancel₀ hP.ne'
    linear_combination (P * P⁻¹) * A' * hnum +
      A' * (-((P * (4 * (P ^ 2 - 1) + 2 * Z ^ 2)) ^ 2 + (2 * P ^ 2 * Z) ^ 2) / (4 * P ^ 3)) * hPP' -
      ((P * (4 * (P ^ 2 - 1) + 2 * Z ^ 2)) ^ 2 + (2 * P ^ 2 * Z) ^ 2) * hg

theorem boozer_var_snd (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasBoozerCoefficients varying s (varChart r) (0, 1) 1 (-1) := by
  have hr1' : r < 1 := by linarith
  intro u
  dsimp only
  rw [show fderiv ℝ (varChart r) u (0, 1) = _ from
    fderiv_chart_snd hr0.le hr1' (isReparam_var hr0.le hr1') u, varChart_apply]
  set a := varA r u.1
  have hP : 0 < rho r a := rho_pos hr0.le hr1' a
  have hden := gradient_norm_ne_zero hr0 hr1 a
  rw [varying_frame hP.ne']
  refine ⟨?_, ?_⟩
  · rw [inner_frame]; field_simp; ring
  · rw [c_row_frame, div_eq_iff hden]; field_simp; ring

theorem isJointChart_var (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    IsJointChart (leaf (U \ Γ) s (r ^ 2)) varying s (varChart r) := by
  have hr1' : r < 1 := by linarith
  have hκ := varKappa_pos hr0.le hr1'
  exact {
    contDiff := contDiff_chart hr0.le hr1' (isReparam_var hr0.le hr1')
    range_eq := range_chart hr0 hr1 (isReparam_var hr0.le hr1')
    fibers := chart_eq_iff hr0 hr1' (isReparam_var hr0.le hr1')
    immersion := injective_of_boozer (boozer_var_fst hr0 hr1) (boozer_var_snd hr0 hr1)
      (by intro h; nlinarith)
    coefficients := ⟨varBeta r, 1, -(varKappa r) / 4 - varBeta r, -1, boozer_var_fst hr0 hr1,
      boozer_var_snd hr0 hr1⟩ }

/-- The strength along the varying chart, as a function of the first angle. -/
def varStrength (r θ : ℝ) : ℝ :=
  √((-2 * rho r (varA r θ) * zeta r (varA r θ)) ^ 2 + (rho r (varA r θ))⁻¹ ^ 2 +
    (4 * (rho r (varA r θ) ^ 2 - 1) + 2 * zeta r (varA r θ) ^ 2) ^ 2)

theorem hasPrimitivePhase_var (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    HasPrimitivePhase varying (varChart r) 1 0 (varStrength r) := by
  have hr1' : r < 1 := by linarith
  have hw := continuous_varWeight hr0.le hr1'
  have hp := varWeight_periodic hr0.le hr1'
  have hpos := varWeight_pos hr0.le hr1'
  refine ⟨by decide, fun θ => ?_, ?_, fun u => ?_⟩
  · simp only [varStrength, varA, reparam_add_period hw hp hpos,
      rho_periodic (r := r) (reparam (varWeight r) θ),
      zeta_periodic (r := r) (reparam (varWeight r) θ)]
  · refine ⟨0, thetaOf (varWeight r) π, ?_⟩
    have hA0 : varA r 0 = 0 := reparam_zero hw hp hpos
    have hAπ : varA r (thetaOf (varWeight r) π) = π := reparam_thetaOf hw hp hpos π
    simp only [varStrength, hA0, hAπ]
    have z0 : zeta r 0 = 0 := by simp [zeta]
    have zπ : zeta r π = 0 := by simp [zeta]
    have r0 : rho r 0 ^ 2 = 1 + r := by rw [rho_sq hr0.le hr1', cos_zero]; ring
    have rπ : rho r π ^ 2 = 1 - r := by rw [rho_sq hr0.le hr1', cos_pi]; ring
    rw [z0, zπ]
    intro h
    have h2 := congrArg (fun x => x ^ 2) h
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), inv_pow, inv_pow, r0,
      rπ] at h2
    have h3 : (1 + r)⁻¹ = (1 - r)⁻¹ := by linear_combination h2
    rw [inv_inj] at h3
    linarith
  · simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, sub_zero, varStrength]
    rw [varChart_apply, varying_frame (rho_pos hr0.le hr1' _).ne', norm_frame]

end

end QS.FillingExample
