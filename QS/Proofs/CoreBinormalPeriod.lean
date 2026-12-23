module

public import QS.Proofs.CoreVariation
public import QS.Defs.CoreRotation
import QS.Lib.Vector3
import QS.Proofs.ResonantBandFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Compactness.Compact

/-! From a vanishing first variation to actual rotation.

If `U = aK - R` vanishes on a neighborhood of the core, then `R = aK` there, `Ka = div U = 0`,
and the least periods `2π` of both actions force `a = 1` near the core. Here this is
`matchesRotationNearCore_of_varU`.

* `Ka = 0`: `fderiv_coeff_generator_eq_zero`, from `div U = Ka` (`div K = div R = 0`).
* `a = 1` on the core: `coeff_eq_one`, from `K = R` there.
* the saturated neighborhood `{y | Φ_v y ∈ W' for v ∈ [0, 2π]}` is open by the tube lemma.
* on a whole orbit `a` is a constant `a₀`, so `K = R_{o, e/a₀}` there, and
  `QS.ResonantBand.norm_eq_one_of_free` gives `|a₀| = 1`, hence `a₀ = 1`.

No rank, kernel or binormal condition enters. `BinormalTraceRotation` and `ZeroHessianRotation`
can use the same step. -/

public section

namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ}

/-- `div U = Ka`. -/
theorem divergence_varU (hS : Setting W B K p) (o e : E3) {x : E3} (hx : x ∈ W) :
    divergence (varU B K o e) x = fderiv ℝ (coeff B K o e) x (K x) := by
  have e1 : varU B K o e = fun y => coeff B K o e y • K y - rotationField o e y := rfl
  rw [e1, divergence_sub_rot (X := fun y => coeff B K o e y • K y) (hS.dsmulK o e hx),
    divergence_smul (hS.dcoeff o e hx) (hS.dK hx), hS.generator_solenoidal x hx, mul_zero,
    add_zero]

/-- Where `U` vanishes on an open set, `Ka = 0`. -/
theorem fderiv_coeff_generator_eq_zero (hS : Setting W B K p) (o e : E3) {V : Set E3}
    (hV : IsOpen V) (hU : ∀ y ∈ V, varU B K o e y = 0) {x : E3} (hxW : x ∈ W) (hxV : x ∈ V) :
    fderiv ℝ (coeff B K o e) x (K x) = 0 := by
  rw [← divergence_varU hS o e hxW]
  have h : varU B K o e =ᶠ[𝓝 x] fun _ => (0 : E3) :=
    Filter.eventually_of_mem (hV.mem_nhds hxV) hU
  rw [divergence_congr h, divergence_eq_sum3]
  simp [partialDeriv]

/-- On the core, where `K = R`, the coefficient is one. -/
theorem coeff_eq_one (hS : Setting W B K p) {o e x : E3} (hx : x ∈ W)
    (hK : K x = rotationField o e x) : coeff B K o e x = 1 := by
  have h0 := hS.pairing_ne x hx
  rw [coeff, ← hK]
  exact div_self h0

variable {U Γ : Set E3} {Φ : ℝ → E3 → E3}

/-- Every point of an orbit is reached at a time in `[0, 2π]`. -/
theorem exists_time_mem_Icc (act : IsFreeCircleAction U Φ K) {y : E3} (hy : y ∈ U) (v : ℝ) :
    ∃ w ∈ Icc 0 (2 * Real.pi), Φ v y = Φ w y := by
  have hp : 0 < 2 * Real.pi := Real.two_pi_pos
  have hmem := toIcoMod_mem_Ico hp 0 v
  rw [zero_add] at hmem
  refine ⟨toIcoMod hp 0 v, Ico_subset_Icc_self hmem, ?_⟩
  have h := self_sub_toIcoMod_eq_mul hp 0 v
  have hv : v = toIcoMod hp 0 v + (toIcoDiv hp 0 v : ℝ) * (2 * Real.pi) := by linarith
  conv_lhs => rw [hv]
  rw [act.add y hy]
  congr 1
  exact (act.free y hy _).mpr ⟨toIcoDiv hp 0 v, by ring⟩

/-- The points whose orbit stays in an open set form an open set (tube lemma). -/
theorem isOpen_saturated (act : IsFreeCircleAction U Φ K) (hU : IsOpen U) {V : Set E3}
    (hV : IsOpen V) : IsOpen {y | y ∈ U ∧ ∀ v ∈ Icc 0 (2 * Real.pi), Φ v y ∈ V} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hy, hyV⟩
  have hc : ∀ v : ℝ, ContinuousAt (fun z : E3 × ℝ => Φ z.2 z.1) (y, v) := by
    intro v
    have h1 : ContinuousAt (Function.uncurry Φ) (v, y) :=
      act.smooth.continuousOn.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hy⟩)
    have h2 := h1.comp (f := Prod.swap) (x := (y, v)) continuous_swap.continuousAt
    exact h2
  have hev := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).eventually_forall_of_forall_eventually
    (x₀ := y) (P := fun z v => Φ v z ∈ V)
    (fun v hv => (hc v).eventually_mem (hV.mem_nhds (hyV v hv)))
  filter_upwards [hev, hU.mem_nhds hy] with z hz hzU
  exact ⟨hzU, hz⟩

/-- **From `U = 0` to rotation.** If `U = aK - R` vanishes on an open neighborhood `V` of the
core, then `K = R` on an open neighborhood of the core. Here `R = e × (x - o)` with `|e| = 1`,
`K = R` on the core, the action of `K` is free with period `2π`, and the core is invariant. -/
theorem matchesRotationNearCore_of_varU (act : IsFreeCircleAction U Φ K) (hUo : IsOpen U)
    (horb : ∀ x ∈ Γ, ∀ v : ℝ, Φ v x ∈ Γ) {o e : E3} (he : ‖e‖ = 1)
    (hK0 : ∀ x ∈ Γ, K x = rotationField o e x)
    (hS : Setting W B K p) (hΓW : Γ ⊆ W) (hWU : W ⊆ U) {V : Set E3} (hV : IsOpen V)
    (hΓV : Γ ⊆ V) (hU : ∀ y ∈ V, varU B K o e y = 0) : MatchesRotationNearCore U Γ K o e := by
  have hac : ContinuousOn (coeff B K o e) W := fun x hx =>
    (hS.dcoeff o e hx).continuousAt.continuousWithinAt
  have hW'o : IsOpen ((W ∩ coeff B K o e ⁻¹' Metric.ball 1 (1 / 2)) ∩ V) :=
    (hac.isOpen_inter_preimage hS.isOpen Metric.isOpen_ball).inter hV
  have hΓW' : Γ ⊆ (W ∩ coeff B K o e ⁻¹' Metric.ball 1 (1 / 2)) ∩ V := fun x hx =>
    ⟨⟨hΓW hx, by
      rw [mem_preimage, coeff_eq_one hS (hΓW hx) (hK0 x hx)]
      exact Metric.mem_ball_self (by norm_num)⟩, hΓV hx⟩
  refine ⟨_, isOpen_saturated act hUo hW'o, fun x hx => ⟨hWU (hΓW hx), fun v _ =>
    hΓW' (horb x hx v)⟩, fun y hy => hy.1, ?_⟩
  rintro y ⟨hyU, hyW'⟩
  have horbW' : ∀ v : ℝ, Φ v y ∈ (W ∩ coeff B K o e ⁻¹' Metric.ball 1 (1 / 2)) ∩ V := by
    intro v
    obtain ⟨w, hw, hvw⟩ := exists_time_mem_Icc act hyU v
    rw [hvw]
    exact hyW' w hw
  have hy0 : Φ 0 y = y := act.zero y hyU
  have hyin := horbW' 0
  rw [hy0] at hyin
  -- the coefficient is constant along the orbit
  have hd : ∀ v : ℝ, HasDerivAt (fun w => coeff B K o e (Φ w y)) 0 v := by
    intro v
    have hm := horbW' v
    have h1 := (hS.dcoeff o e hm.1.1).hasFDerivAt.comp_hasDerivAt v (act.velocity y hyU v)
    rw [fderiv_coeff_generator_eq_zero hS o e hV hU hm.1.1 hm.2] at h1
    exact h1
  have hconst : ∀ v : ℝ, coeff B K o e (Φ v y) = coeff B K o e y := by
    intro v
    have := is_const_of_deriv_eq_zero (f := fun w => coeff B K o e (Φ w y))
      (fun v => (hd v).differentiableAt) (fun v => (hd v).deriv) v 0
    simpa only [hy0] using this
  have ha₀ : dist (coeff B K o e y) 1 < 1 / 2 := hyin.1.2
  rw [Real.dist_eq] at ha₀
  have ha₀pos : 0 < coeff B K o e y := by linarith [(abs_lt.mp ha₀).1]
  -- on the orbit, `K` is the rotation field of `e / a₀`
  have hOU : range (fun v => Φ v y) ⊆ U := by
    rintro _ ⟨v, rfl⟩
    exact hWU (horbW' v).1.1
  have hOinv : ∀ x ∈ range (fun v => Φ v y), ∀ v : ℝ, Φ v x ∈ range (fun v => Φ v y) := by
    rintro _ ⟨w, rfl⟩ v
    exact ⟨v + w, act.add y hyU v w⟩
  have hKO : EqOn K (rotationField o ((coeff B K o e y)⁻¹ • e)) (range (fun v => Φ v y)) := by
    rintro _ ⟨v, rfl⟩
    have hU0 := hU _ (horbW' v).2
    rw [varU, sub_eq_zero, hconst v] at hU0
    rw [QS.ResonantBand.rotationField_smul, ← hU0, smul_smul, inv_mul_cancel₀ ha₀pos.ne',
      one_smul]
  have hnorm := QS.ResonantBand.norm_eq_one_of_free act hOU hOinv hKO ⟨0, hy0⟩
  rw [norm_smul, he, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos ha₀pos, inv_eq_one]
    at hnorm
  have hU0 := hU y hyin.2
  rw [varU, sub_eq_zero, hnorm, one_smul] at hU0
  exact hU0

end QS.CoreBinormal
