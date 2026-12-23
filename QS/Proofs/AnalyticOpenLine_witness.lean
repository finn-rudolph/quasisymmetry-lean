module

public import QS.Statements.AnalyticOpenLine_witness
import QS.Proofs.AnalyticAxisymmetry_witness
import QS.Proofs.AnalyticIntervalReduction
import QS.Proofs.FillingExampleFillings
import QS.Proofs.JointBoozerFlow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.IntermediateValue

/-! # The witness of the theorem for a field with an open line

A field line of the varying-pressure filling that is not closed. On the
surface `s = r²` the meridian angle `α` has speed `−4ρ` and the azimuth
has speed `ρ⁻²`. Counted in full turns, the azimuth advances by a quarter
of the mean of `ρ⁻³` during one turn of the meridian angle. This advance
is continuous in `r` and not constant, so it is irrational on some
surface, and the lines there do not close. -/

namespace QS

open Real FillingExample

/-- Continuity of the mean of ρ⁻³, including the limiting meridian at r = 0. -/
private theorem continuousOn_advance :
    ContinuousOn (fun r => resKappa r / 4) (Set.Icc 0 (1 / 4)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let w := fun r : Set.Icc (0 : ℝ) (1 / 4) => resWeight r.val
  have hw : Continuous (Function.uncurry w) := by
    unfold Function.uncurry w resWeight
    refine Continuous.inv₀ ?_ ?_
    · unfold rho
      fun_prop
    · intro p
      exact (pow_pos (rho_pos p.1.property.1 (lt_of_le_of_lt p.1.property.2 (by norm_num)) _) 3).ne'
  have hc : Continuous (fun r => prim (w r) (2 * π)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hw 0 (2 * π)
  exact (hc.div_const (2 * π)).div_const 4

/-- The gap above the tangent line to (1 + y)^(-3/2) at y = 0,
factored in the positive variable x = √(1 + y). -/
private theorem weight_gap {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (a : ℝ) :
    resWeight r a - (1 - (3 / 2 * r) * cos a) =
      (rho r a - 1) ^ 2 * (3 * rho r a ^ 3 + 6 * rho r a ^ 2 + 4 * rho r a + 2) /
      (2 * rho r a ^ 3) := by
  have hx := rho_pos hr hr' a
  unfold resWeight
  rw [mul_assoc, show r * cos a = rho r a ^ 2 - 1 by linarith [rho_sq hr hr' a]]
  field_simp
  ring

/-- Each positive radius gives strictly more than a quarter turn. -/
private theorem advance_gt {r : ℝ} (hr : 0 < r) (hr' : r < 1) : 1 / 4 < resKappa r / 4 := by
  have hπ : 0 < 2 * π := by positivity
  have hf : Continuous (fun a => (1 : ℝ) - (3 / 2 * r) * cos a) := by fun_prop
  have hlt : (∫ a in (0 : ℝ)..(2 * π), 1 - (3 / 2 * r) * cos a) <
      prim (resWeight r) (2 * π) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hπ hf.continuousOn (continuous_resWeight hr.le hr').continuousOn
    · intro a _
      have hx := rho_pos hr.le hr' a
      rw [← sub_nonneg, weight_gap hr.le hr']
      positivity
    · refine ⟨0, ⟨le_rfl, hπ.le⟩, ?_⟩
      have hx := rho_pos hr.le hr' 0
      have hne : rho r 0 - 1 ≠ 0 := by
        have hsq := rho_sq hr.le hr' 0
        rw [cos_zero] at hsq
        intro he
        rw [sub_eq_zero.mp he] at hsq
        linarith
      rw [← sub_pos, weight_gap hr.le hr']
      positivity
  rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun a => (3 / 2 * r) * cos a)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_cos).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cos, sin_two_pi, sin_zero,
    intervalIntegral.integral_const] at hlt
  simp at hlt
  have : 1 < resKappa r := (one_lt_div hπ).mpr hlt
  linarith

private theorem irrational_advance : ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ Irrational (resKappa r / 4) := by
  have h0 : resKappa 0 = 1 := by
    simp [resKappa, prim, resWeight, rho, Real.pi_ne_zero]
  have hlt : resKappa 0 / 4 < resKappa (1 / 4) / 4 := by
    rw [h0]
    exact advance_gt (by norm_num) (by norm_num)
  obtain ⟨v, hv, hlo, hhi⟩ := exists_irrational_btwn hlt
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo (by norm_num) continuousOn_advance
    (show v ∈ Set.Ioo _ _ from ⟨hlo, hhi⟩)
  exact ⟨r, hr.1, hr.2.trans (by norm_num), hv⟩

/-- Invert the primitive of 1/ρ to run the meridian in magnetic time. -/
private theorem meridian_angle {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ a : ℝ → ℝ, a 0 = 0 ∧ Function.Injective a ∧
      ∀ t, HasDerivAt a (-4 * rho r (a t)) t := by
  let w := fun u => (rho r u)⁻¹
  have hw : Continuous w := (continuous_rho hr.le hr').inv₀ fun u => (rho_pos hr.le hr' u).ne'
  have hp : Function.Periodic w (2 * π) := fun u => by simp only [w, rho_periodic u]
  have hpos : ∀ u, 0 < w u := fun u => inv_pos.mpr (rho_pos hr.le hr' u)
  have ht := prim_period_pos hw hpos
  let c := -4 * (2 * π / prim w (2 * π))
  have hc : c ≠ 0 := by unfold c; positivity
  refine ⟨fun t => reparam w (c * t), ?_, ?_, ?_⟩
  · simp only [mul_zero, reparam_zero hw hp hpos]
  · intro t t' he
    exact mul_left_cancel₀ hc ((reparam_strictMono hw hp hpos).injective he)
  · intro t
    have H := (hasDerivAt_reparam hw hp hpos (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
    refine H.congr_deriv ?_
    simp only [mul_one]
    generalize c * t = τ
    have hR := rho_pos hr.le hr' (reparam w τ)
    rw [reparamDeriv, show w (reparam w τ) = (rho r (reparam w τ))⁻¹ from rfl]
    unfold c
    field_simp

/-- At meridian angle a, the azimuth is −(∫₀ᵃ ρ⁻³)/4. -/
private theorem orbit_deriv {r : ℝ} (hr : 0 < r) (hr' : r < 1) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (-4 * rho r (a t)) t) :
    let ψ := fun u => -prim (resWeight r) u / 4
    let x := fun t => frame (ψ (a t)) (rho r (a t)) 0 (zeta r (a t))
    ∀ t, HasDerivAt x (varying (x t)) t := by
  intro ψ x t
  have hψ : HasDerivAt ψ (-resWeight r (a t) / 4) (a t) :=
    (hasDerivAt_prim (continuous_resWeight hr.le hr') (a t)).neg.div_const 4
  have hR := rho_pos hr.le hr' (a t)
  have H := hasDerivAt_frame (hψ.comp t (ha t))
    ((hasDerivAt_rho hr.le hr' (a t)).comp t (ha t))
    ((hasDerivAt_zeta hr.le hr' (a t)).comp t (ha t))
  refine H.congr_deriv ?_
  unfold x
  rw [varying_frame hR.ne']
  simp only [Function.comp_apply]
  congr 1
  · unfold drho zeta
    field_simp
    ring
  · unfold resWeight
    field_simp
  · unfold dzeta drho zeta
    rw [show rho r (a t) ^ 2 - 1 = r * cos (a t) by linarith [rho_sq hr.le hr' (a t)]]
    field_simp
    ring

/-- In the chart with meridian weight ρ⁻³, the orbit has slope −resKappa/4.
A return would give a rational slope by the two integer windings. -/
private theorem angle_eq_zero_of_return {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    (hirr : Irrational (resKappa r / 4)) :
    let ψ := fun u => -prim (resWeight r) u / 4
    let x := fun u => frame (ψ u) (rho r u) 0 (zeta r u)
    ∀ a, x a = x 0 → a = 0 := by
  intro ψ x a hret
  have hr1 : r < 1 := by linarith
  have hw := continuous_resWeight hr.le hr1
  have hp := resWeight_periodic (r := r)
  have hpos := resWeight_pos hr.le hr1
  let θ := thetaOf (resWeight r)
  have hx (u : ℝ) : x u = resChart r (θ u, ψ u) := by
    simp only [x, resChart, chart, θ, add_zero, reparam_thetaOf hw hp hpos]
  rw [hx a, hx 0] at hret
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := ((isJointChart_res hr hr').fibers _ _).mp hret
  have hθ0 : θ 0 = 0 := thetaOf_zero hw hp hpos
  have hψ0 : ψ 0 = 0 := by simp [ψ, prim_zero]
  simp only [hθ0, hψ0, sub_zero] at hk hm
  by_cases h : (k : ℝ) = 0
  · apply (thetaOf_strictMono hw hp hpos).injective
    show θ a = θ 0
    rw [hk, h, zero_mul, hθ0]
  have hline : resKappa r / 4 * θ a = -ψ a := by
    have := prim_period_pos hw hpos
    unfold resKappa θ thetaOf ψ
    field_simp
  rw [hk, hm] at hline
  exfalso
  apply hirr.ne_rational (-m) k
  rw [eq_div_iff h, Int.cast_neg]
  apply mul_right_cancel₀ (by positivity : 2 * π ≠ 0)
  rw [mul_assoc, hline, neg_mul]

/-- Uniqueness over a putative period forces the explicit trajectory to return. -/
private theorem return_of_closed {x : ℝ → E3} (hx : ∀ t, x t ∈ U)
    (hd : ∀ t, HasDerivAt x (varying (x t)) t) (hcl : OnClosedLine U varying (x 0)) :
    ∃ T : ℝ, 0 < T ∧ x T = x 0 := by
  obtain ⟨Λ, h0, hsub, γ, T, hγ, rfl, hB⟩ := hcl
  obtain ⟨u, hu⟩ := h0
  have hder (t : ℝ) : HasDerivAt γ (varying (γ t)) t := by
    rw [← hB t]
    exact (hγ.contDiff.differentiable one_ne_zero t).hasDerivAt
  have hW : ∀ y ∈ U, ContDiffAt ℝ 1 (fun z => T • varying z) y := fun y hy =>
    ((contDiffOn_varying.of_le le_top).contDiffAt (isOpen_U.mem_nhds hy)).const_smul T
  have heq : x (T * 1) = γ (u + T * 1) := by
    refine JointBoozer.eq_of_ode (f := fun t => x (T * t)) (g := fun t => γ (u + T * t))
      hW ?_ ?_ (by simp [hu])
    · intro t _
      refine ⟨?_, hx _⟩
      simpa only [Function.comp_def, mul_one] using
        (hd (T * t)).scomp t ((hasDerivAt_id' t).const_mul T)
    · intro t _
      refine ⟨?_, hsub (Set.mem_range_self _)⟩
      simpa only [Function.comp_def, mul_one] using
        (hder (u + T * t)).scomp t (((hasDerivAt_id' t).const_mul T).const_add u)
  rw [mul_one, hγ.periodic u, hu] at heq
  exact ⟨T, hγ.period_pos, heq⟩

private theorem varying_open_line : ∃ y ∈ U, ¬ OnClosedLine U varying y := by
  obtain ⟨r, hr, hr', hirr⟩ := irrational_advance
  have hr1 : r < 1 := by linarith
  obtain ⟨a, ha0, hainj, ha⟩ := meridian_angle hr hr1
  let ψ := fun u => -prim (resWeight r) u / 4
  let x := fun t => frame (ψ (a t)) (rho r (a t)) 0 (zeta r (a t))
  have hx (t : ℝ) : x t ∈ U := by
    change s (x t) < 1 / 4
    unfold x
    rw [s_frame_meridian hr.le hr1]
    exact (sq_mem_I hr hr').2
  refine ⟨x 0, hx 0, fun hcl => ?_⟩
  obtain ⟨T, hT, hret⟩ := return_of_closed hx (orbit_deriv hr hr1 ha) hcl
  unfold x at hret
  rw [ha0] at hret
  exact hT.ne' (hainj ((angle_eq_zero_of_return hr hr' hirr (a T) hret).trans ha0.symm))

public theorem AnalyticOpenLine_witness.proof : AnalyticOpenLine_witness := by
  intro p₀
  obtain ⟨hN, hB, hs, hI, hQ, hp⟩ := AnalyticAxisymmetry_witness.proof p₀
  have ht : (1 / 8 : ℝ) ∈ Set.Ioo 0 (1 / 4 + expNegInvGlue (1 / 4 - 1 / 8)) :=
    ⟨by norm_num, lt_add_of_lt_of_nonneg (by norm_num) (expNegInvGlue.nonneg _)⟩
  exact ⟨hN, hB, hs, varying_open_line, hI.1 ht,
    accPt_quasisymmetricLabels hI.1 (hI.2.1.mem_nhds ht) hQ, hp⟩

end QS
