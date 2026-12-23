module

public import QS.Defs.CoreAction
public import QS.Defs.CoreRotation
public import QS.Proofs.CoreVariation
import QS.Proofs.CoreVariationRows
import QS.Proofs.PropagateFlow
import QS.Lib.Vector3
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The passage from flatness to equality for `BinormalTraceRotation`.

Once `U = aK - R` vanishes on an open set `W` around the core, `R = aK` there, `Ka = 0`
because `div U = Ka`, and on a neighborhood saturated by the circle action the curve
`v ↦ Φ (a v) y` is the rotation flow through `y`. Its return after angle `2π` and the freeness
of the action force `a ∈ ℤ`; continuity and `a = 1` on the core give `a = 1`.

* `coeff_eq_one`: value agreement on the core gives `a = 1` there.
* `fderiv_coeff_generator_eq_zero`: `U = 0` on an open set gives `Ka = 0` there.
* `exists_saturated`: compactness of the core and of one period give an open neighborhood whose
  whole orbits stay in a prescribed open neighborhood of the core.
* `matchesRotationNearCore_of_varU`: the passage itself. -/

public section

namespace QS.CoreTrace

open Set Filter Topology
open scoped ContDiff
open QS.CoreVariation

/-- The axis circle is compact. -/
theorem isCompact_axisCircle {Γ : Set E3} {o e : E3} {r : ℝ} (h : IsAxisCircle Γ o e r) :
    IsCompact Γ := by
  rw [h.2.2]
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const)
      continuous_const).inter (isClosed_eq (continuous_id.sub continuous_const).norm
      continuous_const)
  · exact (Metric.isBounded_closedBall (x := o) (r := r)).subset fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.2.le

/-- Where `K = R` in value and `A ≠ 0`, the coefficient `a = (B·R)/A` is one. -/
theorem coeff_eq_one {B K : E3 → E3} {o e x : E3} (hK : K x = rotationField o e x)
    (hA : angularPairing B K x ≠ 0) : coeff B K o e x = 1 := by
  have h : inner ℝ (B x) (rotationField o e x) = angularPairing B K x := by
    rw [angularPairing, hK]
  rw [coeff, h, div_self hA]

/-- `div U = Ka`, so `U = 0` on an open set forces `Ka = 0` there. -/
theorem fderiv_coeff_generator_eq_zero {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ}
    (hS : Setting W B K p) {o e : E3} (hU : ∀ y ∈ W, varU B K o e y = 0) {x : E3}
    (hx : x ∈ W) : fderiv ℝ (coeff B K o e) x (K x) = 0 := by
  have e1 : varU B K o e = fun y => coeff B K o e y • K y - rotationField o e y := rfl
  have hdiv : divergence (varU B K o e) x = fderiv ℝ (coeff B K o e) x (K x) := by
    rw [e1, divergence_sub_rot (X := fun y => coeff B K o e y • K y) (hS.dsmulK o e hx),
      divergence_smul (hS.dcoeff o e hx) (hS.dK hx), hS.generator_solenoidal x hx, mul_zero,
      add_zero]
  have hev : varU B K o e =ᶠ[𝓝 x] fun _ => (0 : E3) :=
    Filter.eventuallyEq_of_mem (hS.isOpen.mem_nhds hx) fun y hy => hU y hy
  rw [← hdiv, divergence_congr hev]
  simp [divergence, partialDeriv]

/-- A neighborhood of the core whose whole orbits stay in a given open neighborhood `W` of the
core. Uses only continuity of the action, its period `2π` and compactness of the core. -/
theorem exists_saturated {U Γ W : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (act : IsFreeCircleAction U Φ K) (hU : IsOpen U) (hΓ : IsCompact Γ) (hΓU : Γ ⊆ U)
    (horb : ∀ x ∈ Γ, ∀ v, Φ v x ∈ Γ) (hW : IsOpen W) (hΓW : Γ ⊆ W) :
    ∃ W' : Set E3, IsOpen W' ∧ Γ ⊆ W' ∧ W' ⊆ W ∩ U ∧ ∀ y ∈ W', ∀ v, Φ v y ∈ W := by
  have hc : ContinuousOn (Function.uncurry Φ) (univ ×ˢ U) := act.smooth.continuousOn
  have hN : IsOpen ((univ ×ˢ U) ∩ Function.uncurry Φ ⁻¹' W) :=
    hc.isOpen_inter_preimage (isOpen_univ.prod hU) hW
  have hsub : Icc 0 (2 * Real.pi) ×ˢ Γ ⊆ (univ ×ˢ U) ∩ Function.uncurry Φ ⁻¹' W := by
    rintro ⟨v, x⟩ ⟨_, hx⟩
    exact ⟨⟨trivial, hΓU hx⟩, hΓW (horb x hx v)⟩
  obtain ⟨u, w, -, hw, hu, hΓw, huw⟩ := generalized_tube_lemma isCompact_Icc hΓ hN hsub
  refine ⟨w ∩ (W ∩ U), hw.inter (hW.inter hU), fun x hx => ⟨hΓw hx, hΓW hx, hΓU hx⟩,
    inter_subset_right, fun y hy v => ?_⟩
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have ht : toIcoMod hp 0 v ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := toIcoMod_mem_Ico hp 0 v
  have hv : v = toIcoMod hp 0 v + toIcoDiv hp 0 v • (2 * Real.pi) :=
    (toIcoMod_add_toIcoDiv_zsmul hp 0 v).symm
  have hper : Φ (toIcoDiv hp 0 v • (2 * Real.pi)) y = y :=
    (act.free y hy.2.2 _).2 ⟨toIcoDiv hp 0 v, by rw [sub_zero, zsmul_eq_mul]⟩
  rw [hv, act.add y hy.2.2, hper]
  have hmem : (toIcoMod hp 0 v, y) ∈ u ×ˢ w :=
    ⟨hu ⟨ht.1, by linarith [ht.2]⟩, hy.1⟩
  exact (huw hmem).2

/-- The rotation returns after one full turn. -/
theorem rotatePoint_two_pi (o e y : E3) : rotatePoint o e (2 * Real.pi) y = y := by
  simp [rotatePoint, rotateVector, Real.cos_two_pi, Real.sin_two_pi]

/-- **Flatness to equality.** If `U = aK - R` vanishes on an open set `W` between the core and the
solid on which the variation setting holds, then `K = R` on an open neighborhood of the core.
Only the value agreement `K = R` on `Γ` is used besides. -/
theorem matchesRotationNearCore_of_varU {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    {I : Set ℝ} {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (hcirc : IsAxisCircle Γ o e r)
    (hK : ∀ x ∈ Γ, K x = rotationField o e x) {W : Set E3} (hS : Setting W B K p)
    (hΓW : Γ ⊆ W) (hU : ∀ y ∈ W, varU B K o e y = 0) :
    MatchesRotationNearCore U Γ K o e := by
  have act := hC.extended.action
  have hΓU : Γ ⊆ U := hF.axis.1
  have horb : ∀ x ∈ Γ, ∀ v, Φ v x ∈ Γ := fun x hx v => hC.orbit x hx ▸ ⟨v, rfl⟩
  set W₂ := W ∩ coeff B K o e ⁻¹' Ioo (1 / 2 : ℝ) (3 / 2) with hW₂
  have hW₂o : IsOpen W₂ :=
    (hS.coeff_smooth o e).continuousOn.isOpen_inter_preimage hS.isOpen isOpen_Ioo
  have hΓW₂ : Γ ⊆ W₂ := fun x hx => ⟨hΓW hx, by
    show coeff B K o e x ∈ Ioo (1 / 2 : ℝ) (3 / 2)
    rw [coeff_eq_one (hK x hx) (hS.pairing_ne x (hΓW hx))]
    norm_num⟩
  obtain ⟨W', hW'o, hΓW', hW'sub, hsat⟩ :=
    exists_saturated act hF.equilibrium.isOpen (isCompact_axisCircle hcirc) hΓU horb hW₂o hΓW₂
  refine ⟨W', hW'o, hΓW', fun y hy => (hW'sub hy).2, fun y hy => ?_⟩
  have hyW₂ : y ∈ W₂ := (hW'sub hy).1
  have hyU : y ∈ U := (hW'sub hy).2
  have hzW : ∀ v, Φ v y ∈ W := fun v => (hsat y hy v).1
  -- `a` is constant along the orbit of `y`.
  have hconst : ∀ v, coeff B K o e (Φ v y) = coeff B K o e y := by
    have hd : ∀ v, HasDerivAt (fun w => coeff B K o e (Φ w y)) 0 v := by
      intro v
      have h1 := (hS.dcoeff o e (hzW v)).hasFDerivAt.comp_hasDerivAt v (act.velocity y hyU v)
      rw [fderiv_coeff_generator_eq_zero hS hU (hzW v)] at h1
      exact h1
    intro v
    have h2 := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt)
      (fun w => (hd w).deriv) v 0
    rw [h2, act.zero y hyU]
  set α := coeff B K o e y with hαdef
  -- Along the orbit `α K = R`.
  have hα : ∀ v, α • K (Φ v y) = rotationField o e (Φ v y) := by
    intro v
    have h0 : varU B K o e (Φ v y) = 0 := hU _ (hzW v)
    rw [varU, hconst v, sub_eq_zero] at h0
    exact h0
  -- The rescaled orbit is the rotation flow.
  have hode : (fun w => Φ (α * w) y) = fun w => rotatePoint o e w y := by
    refine ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
      (K := ‖crossLeftCLM e‖₊) (t₀ := 0) (f := fun w => Φ (α * w) y)
      (g := fun w => rotatePoint o e w y)
      (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
      (fun t => ⟨?_, trivial⟩)
      (fun t => ⟨hasDerivAt_rotatePoint hcirc.1 y t, trivial⟩)
      (by simp only [mul_zero, act.zero y hyU, rotatePoint_zero])
    have hh : HasDerivAt (fun w : ℝ => α * w) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h1 := (act.velocity y hyU (α * t)).scomp t hh
    rw [hα (α * t)] at h1
    exact h1
  -- One full turn: `Φ (2πα) y = y`, so `α` is an integer.
  have hret : Φ (α * (2 * Real.pi)) y = y := by
    rw [show Φ (α * (2 * Real.pi)) y = rotatePoint o e (2 * Real.pi) y from congrFun hode _,
      rotatePoint_two_pi]
  obtain ⟨k, hk⟩ := (act.free y hyU _).1 hret
  have hαk : α = k := by
    have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    rw [sub_zero] at hk
    exact mul_right_cancel₀ hp.ne' hk
  have hαI : α ∈ Ioo (1 / 2 : ℝ) (3 / 2) := hyW₂.2
  have hk1 : k = 1 := by
    rw [hαk] at hαI
    have h1 : (0 : ℝ) < k := by linarith [hαI.1]
    have h2 : (k : ℝ) < 2 := by linarith [hαI.2]
    have h1' : (0 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (2 : ℤ) := by exact_mod_cast h2
    omega
  have h0 := hα 0
  rw [act.zero y hyU, hαk, hk1, Int.cast_one, one_smul] at h0
  exact h0

end QS.CoreTrace
