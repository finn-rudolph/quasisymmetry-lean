module

public import QS.Defs.AxialData
import QS.Lib.Vector3
import QS.Lib.SmoothFlowBasic
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AxialStrengthCore
import QS.Proofs.CoreActionCongr
import QS.Proofs.CoreActionDense
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Values on the axis of an action extended across it.

* `eq_on_core_of_factor`: a function continuous on `U` that is a function of the label off `Γ`
  is constant on `Γ` (limits along small leaves, `exists_leaf_near`).
* `critical_on_core`: the extended primitive is critical on `Γ` (two rays,
  `fderiv_eq_zero_of_leafwise`).
* `generator_on_core`: hence `B × K = 0` and `K = (A/F) B` on `Γ`.
* `orbit_eq_core`: if `K = c B` on `Γ` with a constant `c ≠ 0`, the orbit of each core point is
  `Γ` (uniqueness of integral curves, `eqOn_Ioo_of_ode`).
* `curvature_pos_core`: an action preserving `F` and transitive on `Γ` carries `∇F ≠ 0` from one
  curved point to all of `Γ`, where `∇F = 2 F₀ c`. -/

public section

namespace QS.CoreAction

open Set Filter Topology
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

theorem eq_smul_of_cross_eq_zero {b k : E3} (hb : b ≠ 0) (h : cross b k = 0) :
    k = (inner ℝ b k / ‖b‖ ^ 2) • b := by
  have h1 := cross_cross_eq_left b k b
  rw [h, cross_zero_left, real_inner_self_eq_norm_sq, real_inner_comm b k] at h1
  have hn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb)
  rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 h1.symm, smul_smul, inv_mul_cancel₀ hn,
    one_smul]

theorem fderiv_eq_zero_of_gradient_eq_zero {f : E3 → ℝ} {x : E3} (h : gradient f x = 0) :
    fderiv ℝ f x = 0 := by
  ext1 w
  rw [fderiv_eq_inner_gradient, h, inner_zero_left]
  rfl

theorem gradient_eq_zero_of_fderiv_eq_zero {f : E3 → ℝ} {x : E3} (h : fderiv ℝ f x = 0) :
    gradient f x = 0 := by
  simp [gradient, h]

/-- A function continuous on `U` that factors through the label off the core is constant on the
core. -/
theorem eq_on_core_of_factor (hF : IsAngularFilling U Γ B p s I) {f : E3 → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn f U) (hfg : ∀ y ∈ U \ Γ, f y = g (s y)) :
    ∀ x ∈ Γ, ∀ y ∈ Γ, f x = f y := by
  have hU := isOpen_solid hF
  have hΓU : Γ ⊆ U := hF.axis.1
  intro x hx y hy
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δx, hδx, hx'⟩ := Metric.continuousAt_iff.1
    (hf.continuousAt (hU.mem_nhds (hΓU hx))) (ε / 2) hε2
  obtain ⟨δy, hδy, hy'⟩ := Metric.continuousAt_iff.1
    (hf.continuousAt (hU.mem_nhds (hΓU hy))) (ε / 2) hε2
  obtain ⟨t₁, ht₁, h₁⟩ := Axial.exists_leaf_near hF hx hδx
  obtain ⟨t₂, ht₂, h₂⟩ := Axial.exists_leaf_near hF hy hδy
  have hmin : min t₁ t₂ ∈ I := by
    rcases min_choice t₁ t₂ with h | h <;> rw [h]
    · exact ht₁
    · exact ht₂
  obtain ⟨z, hz, hzx⟩ := h₁ _ hmin (min_le_left _ _)
  obtain ⟨w, hw, hwy⟩ := h₂ _ hmin (min_le_right _ _)
  have hzw : f z = f w := by
    rw [hfg z hz.1, hfg w hw.1, hz.2, hw.2]
  calc dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
    _ = dist (f z) (f x) + dist (f w) (f y) := by rw [dist_comm, hzw]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hx' hzx).le (hy' hwy).le
    _ = ε := add_halves ε

/-- The extended primitive is critical on the core. -/
theorem critical_on_core (hF : IsAngularFilling U Γ B p s I)
    (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) (hP : IsActionPrimitive U B K Ψ) :
    ∀ x ∈ Γ, fderiv ℝ Ψ x = 0 := by
  have hU := isOpen_solid hF
  have hΓU : Γ ⊆ U := hF.axis.1
  obtain ⟨ψ, -, -, hψ⟩ := hR.radial
  have hconst := eq_on_core_of_factor hF hP.smooth.continuousOn hψ
  obtain ⟨t₁, ht₁⟩ := hF.label.interval_nonempty
  intro x hx
  refine Axial.fderiv_eq_zero_of_leafwise hF ht₁ (c := Ψ x) (fun y hy => hconst y hy x hx)
    (fun t _ _ y hy z hz => ?_) hx ?_
  · rw [hψ y hy.1, hψ z hz.1, hy.2, hz.2]
  · exact (hP.smooth.contDiffAt (hU.mem_nhds (hΓU hx))).differentiableAt (by simp)

/-- On the core the generator is parallel to the field. -/
theorem generator_on_core (hF : IsAngularFilling U Γ B p s I)
    (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) (hP : IsActionPrimitive U B K Ψ) :
    ∀ x ∈ Γ, K x = (angularPairing B K x / strengthSq B x) • B x := by
  intro x hx
  have hxU : x ∈ U := hF.axis.1 hx
  have h0 : cross (B x) (K x) = 0 := by
    rw [← hP.gradient_eq x hxU]
    exact gradient_eq_zero_of_fderiv_eq_zero (critical_on_core hF hR hP x hx)
  exact eq_smul_of_cross_eq_zero (hF.equilibrium.nonzero x hxU) h0

/-- The orbit of each core point is the core when `K = c B` there. -/
theorem orbit_eq_core (hF : IsAngularFilling U Γ B p s I) (hA : IsFreeCircleAction U Φ K)
    {c : ℝ} (hc : c ≠ 0) (hK : ∀ x ∈ Γ, K x = c • B x) :
    ∀ x ∈ Γ, Set.range (fun v => Φ v x) = Γ := by
  have hU := isOpen_solid hF
  obtain ⟨hΓU, γ, L, hγ, hrange, hder⟩ := hF.axis
  have hγd : Differentiable ℝ γ := hγ.contDiff.differentiable one_ne_zero
  have hmem : ∀ τ, γ τ ∈ Γ := fun τ => hrange ▸ mem_range_self τ
  have hW : ∀ y ∈ U, ContDiffAt ℝ 1 K y := fun y hy =>
    (hA.generator_smooth.contDiffAt (hU.mem_nhds hy)).of_le (by simp)
  intro x hx
  rw [← hrange] at hx
  obtain ⟨t₀, rfl⟩ := hx
  set g : ℝ → E3 := fun w => γ (t₀ + c * w) with hg
  have hgd : ∀ w, HasDerivAt g (K (g w)) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => t₀ + c * w) c w := by
      simpa using ((hasDerivAt_id w).const_mul c).const_add t₀
    have h2 := (hγd (t₀ + c * w)).hasDerivAt.scomp w h1
    rw [hK _ (hmem _), ← hder]
    exact h2
  have hfg : ∀ w, Φ w (γ t₀) = g w := by
    intro w
    have hw : w ∈ Ioo (-(|w| + 1)) (|w| + 1) := by
      constructor <;> cases abs_cases w <;> linarith
    have h0 : (0 : ℝ) ∈ Ioo (-(|w| + 1)) (|w| + 1) := by
      constructor <;> linarith [abs_nonneg w]
    refine SmoothFlow.eqOn_Ioo_of_ode hW h0 (f := fun w => Φ w (γ t₀)) (g := g)
      (fun t _ => ⟨hA.velocity _ (hΓU (hmem t₀)) t,
        IsFreeCircleAction.mapsTo hA t (hΓU (hmem t₀))⟩)
      (fun t _ => ⟨hgd t, hΓU (hmem _)⟩) ?_ hw
    simp [hg, hA.zero _ (hΓU (hmem t₀))]
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    show Φ w (γ t₀) ∈ Γ
    rw [hfg w]
    exact hmem _
  · intro hy
    rw [← hrange] at hy
    obtain ⟨τ, rfl⟩ := hy
    refine ⟨(τ - t₀) / c, ?_⟩
    simp only [hfg, hg]
    congr 1
    field_simp
    ring

/-- Positive curvature at every core point, transported by the action from one curved point. -/
theorem curvature_pos_core (hF : IsAngularFilling U Γ B p s I) (hA : IsFreeCircleAction U Φ K)
    (hinv : ∀ x ∈ U, ∀ v : ℝ, strengthSq B (Φ v x) = strengthSq B x)
    (horbit : ∀ x ∈ Γ, Set.range (fun v => Φ v x) = Γ) {F₀ : ℝ}
    (hax : HasAxialStrength Γ B p F₀) : ∀ x ∈ Γ, 0 < ‖fieldCurvature B x‖ := by
  have hU := isOpen_solid hF
  have hΓU : Γ ⊆ U := hF.axis.1
  obtain ⟨a₀, ha₀, hcurv⟩ := hax.curved
  intro x hx
  rw [← horbit a₀ ha₀] at hx
  obtain ⟨v, rfl⟩ := hx
  by_contra hle
  have hc0 : fieldCurvature B (Φ v a₀) = 0 := norm_le_zero_iff.1 (not_lt.1 hle)
  have hxΓ : Φ v a₀ ∈ Γ := horbit a₀ ha₀ ▸ mem_range_self v
  have hgx : fderiv ℝ (strengthSq B) (Φ v a₀) = 0 := by
    apply fderiv_eq_zero_of_gradient_eq_zero
    rw [hax.gradient_eq _ hxΓ, hc0, smul_zero]
  have hΦd : DifferentiableAt ℝ (Φ v) a₀ :=
    ((IsFreeCircleAction.contDiffOn_apply hA v).contDiffAt
      (hU.mem_nhds (hΓU ha₀))).differentiableAt (by simp)
  have hev : (strengthSq B ∘ Φ v) =ᶠ[𝓝 a₀] strengthSq B := by
    filter_upwards [hU.mem_nhds (hΓU ha₀)] with y hy using hinv y hy v
  have hga : fderiv ℝ (strengthSq B) a₀ = 0 := by
    rw [← hev.fderiv_eq, fderiv_comp a₀
      (Axial.differentiableAt_strengthSq hF (hΓU hxΓ)) hΦd, hgx,
      ContinuousLinearMap.zero_comp]
  have hgrad := hax.gradient_eq a₀ ha₀
  rw [gradient_eq_zero_of_fderiv_eq_zero hga] at hgrad
  have hF₀ : (2 * F₀) ≠ 0 := by linarith [hax.positive]
  have := (smul_eq_zero.1 hgrad.symm).resolve_left hF₀
  rw [this, norm_zero] at hcurv
  exact lt_irrefl 0 hcurv

end QS.CoreAction
