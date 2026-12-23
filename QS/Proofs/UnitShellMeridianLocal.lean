module

public import QS.Proofs.UnitShellMeridianHodograph
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The profiles and integrable solution at the point `t = π/2` of the meridian: the pressure
derivative `P = P₀/(1 - 3P₀ψ/2)`, the normalized profiles `(K, a)` from the analytic ODE
(`QS.AnalyticODE`), the closed form `c = (L sin t / 2)²(1 + v + cos t / 2)` at flux `0`, the
curve equation `z' = -ρ' f/√c`, and the generic hodograph construction `integrable_solution`
(`UnitShellMeridianHodograph.lean`). -/

@[expose] public section

namespace QS.UnitShell.Meridian

open Set Filter Topology Real QS.CK

noncomputable section

/-- The pressure profile `P = P₀/(1 - 3P₀ψ/2)`, the solution of `P' = 3P²/2`. -/
def Pf (v ψ : ℝ) : ℝ := P0 v / (1 - 3 * P0 v * ψ / 2)

/-- `a'` from the normalized system solved for the derivatives. -/
def aRHS (v ψ K a : ℝ) : ℝ :=
  4 * (1 - K ^ 2 + 2 * a * K * Pf v ψ - 3 * a ^ 2 * Pf v ψ ^ 2 / 4) / (2 * K - a * Pf v ψ)

/-- `K'` from the normalized system solved for the derivatives. -/
def KRHS (v ψ K a : ℝ) : ℝ :=
  2 * K * Pf v ψ - 3 * a * Pf v ψ ^ 2 / 4 + Pf v ψ * aRHS v ψ K a / 4

/-! ### The profiles -/

theorem Pf_zero (v : ℝ) : Pf v 0 = P0 v := by simp [Pf]

theorem Pf_hasDerivAt (v ψ : ℝ) (h : 1 - 3 * P0 v * ψ / 2 ≠ 0) :
    HasDerivAt (Pf v) (3 * Pf v ψ ^ 2 / 2) ψ := by
  have hd : HasDerivAt (fun ψ => 1 - 3 * P0 v * ψ / 2) (-(3 * P0 v / 2)) ψ := by
    have := (((hasDerivAt_id ψ).const_mul (3 * P0 v)).div_const 2).const_sub 1
    convert this using 1
    · rfl
    · ring
  have := (hasDerivAt_const ψ (P0 v)).div hd h
  have e : (0 * (1 - 3 * P0 v * ψ / 2) - P0 v * -(3 * P0 v / 2)) / (1 - 3 * P0 v * ψ / 2) ^ 2 =
      3 * Pf v ψ ^ 2 / 2 := by
    rw [Pf]
    field_simp
    ring
  rw [e] at this
  exact this

theorem Pf_analyticAt (v ψ : ℝ) (h : 1 - 3 * P0 v * ψ / 2 ≠ 0) : AnalyticAt ℝ (Pf v) ψ := by
  show AnalyticAt ℝ (fun ψ => P0 v / (1 - 3 * P0 v * ψ / 2)) ψ
  exact analyticAt_const.fun_div
    (analyticAt_const.fun_sub ((analyticAt_const.fun_mul analyticAt_id).div_const)) h

/-- `2K₀ - a₀P₀ = L(1 - v)(2 + 3v + v²)/(4(e² + v + v²/4)) > 0`. -/
theorem denom_pos {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < 2 * K0 v - a0 v * P0 v := by
  have hs := scale_sq hv.1.le
  have hL := scale_pos v hv.1.le
  have hQ : 0 < 1 / 4 + v + v ^ 2 / 4 := by nlinarith [hv.1]
  have h1 : (2 - v - 3 * scale v ^ 2 * v / 2) * (1 / 4 + v + v ^ 2 / 4) =
      (1 - v) * (2 + 3 * v + v ^ 2) / 4 := by
    linear_combination (-(3 * v / 2)) * hs
  have h2 : 0 < (1 - v) * (2 + 3 * v + v ^ 2) / 4 := by
    have := hv.1
    have : 0 < 1 - v := by linarith [hv.2]
    positivity
  have key : 0 < 2 - v - 3 * scale v ^ 2 * v / 2 := by
    rw [← h1] at h2
    exact pos_of_mul_pos_left h2 hQ.le
  have e : 2 * K0 v - a0 v * P0 v = scale v * (2 - v - 3 * scale v ^ 2 * v / 2) := by
    simp only [K0, a0, P0]
    ring
  rw [e]
  exact mul_pos hL key

/-- **The normalized profiles** solve a nonsingular analytic first-order system. -/
theorem profiles {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ ε > 0, ∃ K a : ℝ → ℝ, AnalyticOnNhd ℝ K (Ioo (-ε) ε) ∧ AnalyticOnNhd ℝ a (Ioo (-ε) ε) ∧
      K 0 = K0 v ∧ a 0 = a0 v ∧ ∀ ψ ∈ Ioo (-ε) ε,
        HasDerivAt K (KRHS v ψ (K ψ) (a ψ)) ψ ∧ HasDerivAt a (aRHS v ψ (K ψ) (a ψ)) ψ ∧
        1 - 3 * P0 v * ψ / 2 ≠ 0 ∧ 2 * K ψ - a ψ * Pf v ψ ≠ 0 := by
  have hden : 2 * K0 v - a0 v * Pf v 0 ≠ 0 := by rw [Pf_zero]; exact (denom_pos hv).ne'
  have hF : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => (KRHS v p.1 p.2.1 p.2.2, aRHS v p.1 p.2.1 p.2.2))
      (0, (K0 v, a0 v)) := by
    have hP : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => Pf v p.1) (0, (K0 v, a0 v)) :=
      AnalyticAt.comp_of_eq (g := Pf v) (f := fun p : ℝ × ℝ × ℝ => p.1)
        (x := ((0 : ℝ), (K0 v, a0 v))) (Pf_analyticAt v 0 (by simp)) analyticAt_fst rfl
    have hK : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.1) (0, (K0 v, a0 v)) :=
      analyticAt_fst.comp analyticAt_snd
    have ha : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => p.2.2) (0, (K0 v, a0 v)) :=
      analyticAt_snd.comp analyticAt_snd
    have hA : AnalyticAt ℝ (fun p : ℝ × ℝ × ℝ => aRHS v p.1 p.2.1 p.2.2) (0, (K0 v, a0 v)) := by
      simp only [aRHS]
      refine AnalyticAt.fun_div ?_ ?_ hden
      · exact analyticAt_const.fun_mul (((analyticAt_const.fun_sub (hK.fun_pow 2)).fun_add
          (((analyticAt_const.fun_mul ha).fun_mul hK).fun_mul hP)).fun_sub
          (((analyticAt_const.fun_mul (ha.fun_pow 2)).fun_mul (hP.fun_pow 2)).div_const))
      · exact (analyticAt_const.fun_mul hK).fun_sub (ha.fun_mul hP)
    refine AnalyticAt.prod ?_ hA
    simp only [KRHS]
    exact (((analyticAt_const.fun_mul hK).fun_mul hP).fun_sub
      (((analyticAt_const.fun_mul ha).fun_mul (hP.fun_pow 2)).div_const)).fun_add
      ((hP.fun_mul hA).div_const)
  obtain ⟨ε, hε, y, hy, hy0, hyd⟩ := AnalyticODE.exists_solution hF
  have hyc : ContinuousAt y 0 := (hy 0 ⟨neg_lt_zero.mpr hε, hε⟩).continuousAt
  have hg : ContinuousAt (fun ψ => 2 * (y ψ).1 - (y ψ).2 * Pf v ψ) 0 :=
    (continuousAt_const.mul (continuous_fst.continuousAt.comp hyc)).sub
      ((continuous_snd.continuousAt.comp hyc).mul (Pf_analyticAt v 0 (by simp)).continuousAt)
  have hg0 : 0 < 2 * (y 0).1 - (y 0).2 * Pf v 0 := by rw [hy0, Pf_zero]; exact denom_pos hv
  have hl : ContinuousAt (fun ψ : ℝ => 1 - 3 * P0 v * ψ / 2) 0 :=
    continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const 2)
  have e1 : ∀ᶠ ψ in 𝓝 (0 : ℝ), 0 < 2 * (y ψ).1 - (y ψ).2 * Pf v ψ := hg.eventually (lt_mem_nhds hg0)
  have e2 : ∀ᶠ ψ in 𝓝 (0 : ℝ), 0 < 1 - 3 * P0 v * ψ / 2 :=
    hl.eventually (lt_mem_nhds (show (0 : ℝ) < 1 - 3 * P0 v * 0 / 2 by norm_num))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.mp (e1.and e2)
  have hsub : ∀ ψ ∈ Ioo (-min ε δ) (min ε δ), ψ ∈ Ioo (-ε) ε ∧ ψ ∈ Metric.ball (0 : ℝ) δ := by
    intro ψ hψ
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    refine ⟨⟨by linarith [hψ.1], by linarith [hψ.2]⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  refine ⟨min ε δ, lt_min hε hδ, fun ψ => (y ψ).1, fun ψ => (y ψ).2,
    fun ψ hψ => analyticAt_fst.comp (hy ψ (hsub ψ hψ).1),
    fun ψ hψ => analyticAt_snd.comp (hy ψ (hsub ψ hψ).1), by simp only [hy0], by simp only [hy0],
    fun ψ hψ => ⟨(hyd ψ (hsub ψ hψ).1).fst, (hyd ψ (hsub ψ hψ).1).snd,
      (hδb ψ (hsub ψ hψ).2).2.ne', (hδb ψ (hsub ψ hψ).2).1.ne'⟩⟩

/-! ### The application to the meridian -/

/-- At flux `0`, `c(x) = L²(x + v)(1/4 - (x - 1)²) = (L sin t / 2)²(1 + v + cos t / 2)`. -/
theorem c_eq (v t : ℝ) (hv : 0 ≤ v) :
    rad t ^ 2 - a0 v - (rad t * (K0 v - P0 v * rad t ^ 2 / 2)) ^ 2 =
      (scale v * Real.sin t / 2) ^ 2 * (1 + v + Real.cos t / 2) := by
  have hs := scale_sq hv
  have hsc := Real.sin_sq_add_cos_sq t
  rw [mul_pow, rad_sq]
  simp only [K0, a0, P0]
  linear_combination (-(1 + Real.cos t / 2)) * hs +
    (-(scale v ^ 2 * (1 + v + Real.cos t / 2) / 4)) * hsc

/-- On the moving arc `0 < t < π`: `c(x) = L²(x + v)(1/4 - (x - 1)²)` at flux `0` and
`z' = -ρ' f/√c`. -/
theorem curve_equation {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 < Real.sin t) :
    -(1 / 4) * w v t = -rad' t * (rad t * (K0 v - P0 v * rad t ^ 2 / 2)) /
      Real.sqrt (rad t ^ 2 - a0 v - (rad t * (K0 v - P0 v * rad t ^ 2 / 2)) ^ 2) := by
  have hL := scale_pos v hv.1.le
  have hD := w_den_pos hv.1.le t
  have hR := rad_pos t
  have hsD := Real.sqrt_pos.mpr hD
  rw [c_eq v t hv.1.le, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_nonneg (mul_nonneg hL.le ht.le) two_pos.le), rad_sq]
  simp only [w, rad', K0, P0]
  field_simp
  ring

/-- `c > 0` at the middle point `t = π/2` of the moving arc. -/
theorem c_pos {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 < rad (π / 2) ^ 2 - a0 v - (rad (π / 2) * (K0 v - P0 v * rad (π / 2) ^ 2 / 2)) ^ 2 := by
  have hL := scale_pos v hv.1.le
  have hD := w_den_pos hv.1.le (π / 2)
  rw [c_eq v _ hv.1.le, Real.sin_pi_div_two]
  positivity

/-- **The integrable arc solution** at the point `t = π/2` of the meridian. -/
theorem localSolution {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : ∃ (P a : ℝ → ℝ) (φ : ℝ × ℝ → ℝ),
    AnalyticAt ℝ P 0 ∧ AnalyticAt ℝ a 0 ∧ a 0 = a0 v ∧ AnalyticAt ℝ φ (curve v (π / 2)) ∧
    (∀ᶠ y in 𝓝 (curve v (π / 2)), d₁ (d₁ φ) y + d₂ (d₂ φ) y =
        d₁ φ y / y.1 - y.1 ^ 2 * P (φ y) - deriv a (φ y) / 2) ∧
    (∀ᶠ t in 𝓝 (π / 2), φ (curve v t) = 0) ∧
    ∀ᶠ y in 𝓝 (curve v (π / 2)), d₁ φ y ^ 2 + d₂ φ y ^ 2 + a (φ y) = y.1 ^ 2 := by
  obtain ⟨ε, hε, K, a, hK, ha, hK0, ha0, hd⟩ := profiles hv
  have hmem0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hPan : AnalyticOnNhd ℝ (Pf v) (Ioo (-ε) ε) := fun ψ hψ => Pf_analyticAt v ψ (hd ψ hψ).2.2.1
  have hsin : ∀ᶠ t in 𝓝 (π / 2), 0 < Real.sin t := by
    have : 0 < Real.sin (π / 2) := by rw [Real.sin_pi_div_two]; exact one_pos
    exact continuousAt_const.eventually_lt Real.continuous_sin.continuousAt this
  have hrad' : rad' (π / 2) ≠ 0 := by
    simp only [rad', Real.sin_pi_div_two]
    have := rad_pos (π / 2)
    exact div_ne_zero (by norm_num) (by positivity)
  have e0 : ∀ ψ ∈ Ioo (-ε) ε, K ψ ^ 2 - 1 - a ψ * KRHS v ψ (K ψ) (a ψ) +
      K ψ * aRHS v ψ (K ψ) (a ψ) / 2 = 0 := by
    intro ψ hψ
    have hne := (hd ψ hψ).2.2.2
    have hA : aRHS v ψ (K ψ) (a ψ) * (2 * K ψ - a ψ * Pf v ψ) =
        4 * (1 - K ψ ^ 2 + 2 * a ψ * K ψ * Pf v ψ - 3 * a ψ ^ 2 * Pf v ψ ^ 2 / 4) := by
      simp only [aRHS]
      exact div_mul_cancel₀ _ hne
    simp only [KRHS]
    linear_combination (1 / 4 : ℝ) * hA
  have e1 : ∀ ψ ∈ Ioo (-ε) ε, KRHS v ψ (K ψ) (a ψ) - 2 * K ψ * Pf v ψ +
      a ψ * (3 * Pf v ψ ^ 2 / 2) / 2 - Pf v ψ * aRHS v ψ (K ψ) (a ψ) / 4 = 0 := by
    intro ψ hψ
    simp only [KRHS]
    ring
  have hc : 0 < cF K (Pf v) a (rad (π / 2)) 0 := by
    simp only [cF, fF, hK0, ha0, Pf_zero]
    exact c_pos hv
  have hcurve : ∀ᶠ t in 𝓝 (π / 2), -(1 / 4) * w v t =
      -rad' t * fF K (Pf v) (rad t) 0 / Real.sqrt (cF K (Pf v) a (rad t) 0) := by
    filter_upwards [hsin] with t ht
    simp only [cF, fF, hK0, ha0, Pf_zero]
    exact curve_equation hv ht
  obtain ⟨φ, hφ, hGS, hzero, hunit⟩ := integrable_solution (P := Pf v)
    (K' := fun ψ => KRHS v ψ (K ψ) (a ψ)) (a' := fun ψ => aRHS v ψ (K ψ) (a ψ))
    (P' := fun ψ => 3 * Pf v ψ ^ 2 / 2) hε hK ha hPan (fun ψ hψ => (hd ψ hψ).1)
    (fun ψ hψ => (hd ψ hψ).2.1) (fun ψ hψ => Pf_hasDerivAt v ψ (hd ψ hψ).2.2.1)
    e0 e1 (fun ψ _ => by ring) (rad_analytic _)
    (height_analytic hv.1.le _) (Eventually.of_forall hasDerivAt_rad)
    (Eventually.of_forall (hasDerivAt_height hv.1.le)) hrad' (rad_pos _) hc hcurve
  exact ⟨Pf v, a, φ, Pf_analyticAt v 0 (by simp), ha 0 hmem0, ha0, hφ, hGS, hzero, hunit⟩

end

end QS.UnitShell.Meridian
