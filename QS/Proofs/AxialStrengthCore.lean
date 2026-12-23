module

public import QS.Defs.AxialData
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AxialStrengthTangent
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The core argument for `AxialStrength`.

Notation: `F = |B|²`, `G = B·∇F = dF(B)`, `Z_F = B × ∇F`.

* `pairing_mul_add_speed_mul`: the undivided identity `A G + a Z_F s = 0` on the punctured solid.
* `hasAxialStrength_of_field_strength_eq_zero`: once `G = 0` on `Γ`, all axial strength data hold
  (positive constant strength, constant critical pressure, `∇F = 2F₀ DT·T`, a curved point).
* `field_strength_eq_zero_of_potential_curved`: under the potential form `G = k(s) Z_F s` (any
  `k`), `G = 0` at every curved point of the core (two-sign maximum principle, no flows).
* `pairing_eventually_ne_zero`: the pairing is nonzero on all sufficiently small leaves, from
  the tangency lemma `cross_field_eq_zero_of_tangent_leaves` (`AxialStrengthTangent`) applied to
  `Z_F` and a curved point. Independent of `G`.

Straight arcs of the axis and the assembly are in `AxialStrengthFlow`. -/

public section

namespace QS

namespace Axial

open Set Filter Topology

open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

/-- The undivided identity `A G + a Z_F s = 0`: apply `dF` to the decomposition
`F K = A B + a ∇s × B` and use `K F = 0`. No differentiability is needed: every term is
a value of the same continuous linear maps `fderiv`. -/
theorem pairing_mul_add_speed_mul {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ}
    {A a : ℝ → ℝ} (hK : IsRegularAngularAction V B s I Φ K Ψ A a) {x : E3} (hx : x ∈ V) :
    A (s x) * fderiv ℝ (strengthSq B) x (B x) +
      a (s x) * fderiv ℝ s x (cross (B x) (gradient (strengthSq B) x)) = 0 := by
  have hdec := congrArg (fderiv ℝ (strengthSq B) x) (hK.decomposition x hx)
  rw [map_smul, hK.strength_deriv x hx, smul_zero, map_add, map_smul, map_smul] at hdec
  have e : fderiv ℝ (strengthSq B) x (cross (gradient s x) (B x)) =
      fderiv ℝ s x (cross (B x) (gradient (strengthSq B) x)) := by
    rw [fderiv_eq_inner_gradient, real_inner_comm, inner_cross_eq, ← fderiv_eq_inner_gradient]
  rw [e, smul_eq_mul, smul_eq_mul] at hdec
  exact hdec.symm

/-! ### Regularity on the solid -/

theorem differentiableAt_field (h : IsAngularFilling U Γ B p s I) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ B x :=
  (h.equilibrium.field_smooth.contDiffAt (h.equilibrium.isOpen.mem_nhds hx)).differentiableAt
    (by simp)

theorem differentiableAt_pressure (h : IsAngularFilling U Γ B p s I) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ p x :=
  (h.equilibrium.pressure_smooth.contDiffAt (h.equilibrium.isOpen.mem_nhds hx)).differentiableAt
    (by simp)

theorem contDiffOn_strengthSq (h : IsAngularFilling U Γ B p s I) :
    ContDiffOn ℝ ∞ (strengthSq B) U :=
  h.equilibrium.field_smooth.norm_sq ℝ

theorem differentiableAt_strengthSq (h : IsAngularFilling U Γ B p s I) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ (strengthSq B) x :=
  ((contDiffOn_strengthSq h).contDiffAt (h.equilibrium.isOpen.mem_nhds hx)).differentiableAt
    (by simp)

/-- `G = dF(B)` is continuous on the solid. -/
theorem continuousOn_field_strength (h : IsAngularFilling U Γ B p s I) :
    ContinuousOn (fun y => fderiv ℝ (strengthSq B) y (B y)) U :=
  ((contDiffOn_strengthSq h).continuousOn_fderiv_of_isOpen h.equilibrium.isOpen (by simp)).clm_apply
    h.equilibrium.field_smooth.continuousOn

/-- `Z_F = B × ∇F` is smooth on the solid. -/
theorem contDiffOn_strength_drift (h : IsAngularFilling U Γ B p s I) :
    ContDiffOn ℝ ∞ (fun y => cross (B y) (gradient (strengthSq B) y)) U :=
  contDiffOn_cross h.equilibrium.field_smooth
    (contDiffOn_gradient (contDiffOn_strengthSq h) h.equilibrium.isOpen)

/-! ### The axial data from `G = 0` on the core -/

/-- The pressure is constant on the core (force balance gives `B·∇p = 0` along the axis orbit). -/
theorem pressure_eq_on_axis (h : IsAngularFilling U Γ B p s I) :
    ∀ x ∈ Γ, ∀ y ∈ Γ, p x = p y :=
  eq_on_axis_of_fderiv_field_eq_zero h.axis
    (fun _ hx => differentiableAt_pressure h (h.axis.1 hx))
    (fun x hx => fderiv_pressure_field_eq_zero (h.equilibrium.balance x (h.axis.1 hx)))

/-- `dp = 0` on the core in all directions: opposite rays meet each small leaf, where `p` is
constant. Independent of the strength and of the action. -/
theorem pressure_critical_on_axis (h : IsAngularFilling U Γ B p s I) :
    ∀ x ∈ Γ, fderiv ℝ p x = 0 := by
  intro x hx
  obtain ⟨t₁, ht₁⟩ := h.label.interval_nonempty
  exact fderiv_eq_zero_of_leafwise h ht₁ (c := p x) (fun y hy => pressure_eq_on_axis h y hy x hx)
    (fun t ht _ y hy z hz => h.label.pressure t ht y hy z hz) hx
    (differentiableAt_pressure h (h.axis.1 hx))

/-- Once the strength is constant along the axis (`G = 0` there), all axial strength data hold. -/
theorem hasAxialStrength_of_field_strength_eq_zero (h : IsAngularFilling U Γ B p s I)
    (hG : ∀ x ∈ Γ, fderiv ℝ (strengthSq B) x (B x) = 0) :
    ∃ F₀ : ℝ, HasAxialStrength Γ B p F₀ := by
  have hΓU : Γ ⊆ U := h.axis.1
  obtain ⟨-, γ, L, -, hrange, -⟩ := h.axis
  have hx₀ : γ 0 ∈ Γ := hrange ▸ mem_range_self 0
  have hBd : ∀ x ∈ Γ, DifferentiableAt ℝ B x := fun x hx => differentiableAt_field h (hΓU hx)
  have hne : ∀ x ∈ Γ, B x ≠ 0 := fun x hx => h.equilibrium.nonzero x (hΓU hx)
  have hF := eq_on_axis_of_fderiv_field_eq_zero h.axis
    (fun x hx => differentiableAt_strengthSq h (hΓU hx)) hG
  have hp := pressure_eq_on_axis h
  have hcrit : ∀ x ∈ Γ, fderiv ℝ p x = 0 := pressure_critical_on_axis h
  set F₀ := strengthSq B (γ 0)
  have hF₀ : 0 < F₀ := by
    simp only [F₀, strengthSq]
    exact pow_pos (norm_pos_iff.2 (hne _ hx₀)) 2
  refine ⟨F₀, ⟨hF₀, fun x hx => hF x hx _ hx₀, ⟨p (γ 0), fun x hx => hp x hx _ hx₀⟩, hcrit,
    fun x hx => ?_, exists_curved_on_axis h.axis hBd hne⟩⟩
  rw [gradient_strengthSq_eq (hBd x hx) (h.equilibrium.balance x (hΓU hx)) (hcrit x hx),
    fieldCurvature_eq (hBd x hx) (hne x hx) (hG x hx), hF x hx _ hx₀, smul_smul,
    mul_assoc, mul_inv_cancel₀ hF₀.ne', mul_one]

/-! ### Strength along the core -/

/-- Under the potential form `G = k(s) Z_F s` on all leaves below `t₁` (any function `k`),
`G = 0` at every curved point of the core.

Proof: at a curved point `Z_F = B × ∇F` is not parallel to `B` (`cross_drift_field_ne_zero`, using
`dp = 0` there). By the two-sign maximum principle (`exists_leaf_fderiv_pos` for `Z_F` and
`-Z_F`), every sufficiently small leaf has points near `x₀` with `Z_F s > 0` and with `Z_F s < 0`.
There `G = k(t) Z_F s` with one value `k(t)`, so `G` cannot keep the sign of `G(x₀)` near `x₀`. -/
theorem field_strength_eq_zero_of_potential_curved (h : IsAngularFilling U Γ B p s I) {t₁ : ℝ}
    (ht₁ : t₁ ∈ I) (k : ℝ → ℝ)
    (hpot : ∀ x ∈ U \ Γ, s x ≤ t₁ → fderiv ℝ (strengthSq B) x (B x) =
      k (s x) * fderiv ℝ s x (cross (B x) (gradient (strengthSq B) x)))
    {x₀ : E3} (hx₀ : x₀ ∈ Γ) (hc : fieldCurvature B x₀ ≠ 0) :
    fderiv ℝ (strengthSq B) x₀ (B x₀) = 0 := by
  by_contra hG
  set g := fderiv ℝ (strengthSq B) x₀ (B x₀) with hg_def
  have hx₀U : x₀ ∈ U := h.axis.1 hx₀
  have hcont : ContinuousAt (fun y => fderiv ℝ (strengthSq B) y (B y) * g) x₀ :=
    ((continuousOn_field_strength h).continuousAt (h.equilibrium.isOpen.mem_nhds hx₀U)).mul
      continuousAt_const
  have hsq : 0 < g * g := mul_self_pos.2 hG
  obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hsq))
  set Z : E3 → E3 := fun y => cross (B y) (gradient (strengthSq B) y) with hZ_def
  have hZc : ContinuousOn Z U := (contDiffOn_strength_drift h).continuousOn
  have hZne : cross (Z x₀) (B x₀) ≠ 0 :=
    cross_drift_field_ne_zero (differentiableAt_field h hx₀U) (h.equilibrium.nonzero x₀ hx₀U)
      (h.equilibrium.balance x₀ hx₀U) (pressure_critical_on_axis h x₀ hx₀) hc
  have hZne' : cross ((fun y => -Z y) x₀) (B x₀) ≠ 0 := by
    simp only [cross_neg_left', neg_ne_zero]; exact hZne
  obtain ⟨t₂, ht₂, hpos⟩ := exists_leaf_fderiv_pos h hZc hx₀ hZne hε
  obtain ⟨t₃, ht₃, hneg⟩ := exists_leaf_fderiv_pos h hZc.neg hx₀ hZne' hε
  set t := min (min t₂ t₃) t₁ with ht_def
  have ht : t ∈ I := by
    have h23 : min t₂ t₃ ∈ I := by
      rcases min_choice t₂ t₃ with hm | hm <;> rw [hm]
      · exact ht₂
      · exact ht₃
    rcases min_choice (min t₂ t₃) t₁ with hm | hm <;> rw [ht_def, hm]
    · exact h23
    · exact ht₁
  have htt₁ : t ≤ t₁ := min_le_right _ _
  obtain ⟨y₁, hy₁, hd₁, hZ₁⟩ := hpos t ht ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨y₂, hy₂, hd₂, hZ₂⟩ := hneg t ht ((min_le_left _ _).trans (min_le_right _ _))
  rw [Pi.neg_apply, map_neg, Left.neg_pos_iff] at hZ₂
  have e₁ := hpot y₁ hy₁.1 (hy₁.2.le.trans htt₁)
  have e₂ := hpot y₂ hy₂.1 (hy₂.2.le.trans htt₁)
  rw [hy₁.2] at e₁
  rw [hy₂.2] at e₂
  have hs₁ := hεG hd₁
  have hs₂ := hεG hd₂
  have hprod : fderiv ℝ (strengthSq B) y₁ (B y₁) * fderiv ℝ (strengthSq B) y₂ (B y₂) ≤ 0 := by
    rw [e₁, e₂]
    have e : k t * fderiv ℝ s y₁ (Z y₁) * (k t * fderiv ℝ s y₂ (Z y₂)) =
        k t ^ 2 * (fderiv ℝ s y₁ (Z y₁) * fderiv ℝ s y₂ (Z y₂)) := by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_nonpos_of_nonneg_of_nonpos hZ₁.le hZ₂.le)
  have h12 := mul_pos hs₁ hs₂
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hprod (mul_self_nonneg g)]

/-! ### The pairing near the core -/

/-- The pairing is nonzero on all sufficiently small leaves: otherwise `Z_F` is tangent to
arbitrarily small leaves, hence parallel to `B` on `Γ` (`cross_field_eq_zero_of_tangent_leaves`); at a
curved point of the axis (`exists_curved_on_axis`) this contradicts `cross_drift_field_ne_zero`.
Independent of the strength along the axis. -/
theorem pairing_eventually_ne_zero (h : IsAngularFilling U Γ B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (hK : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) :
    ∃ t₀ ∈ I, ∀ t ∈ I, t < t₀ → A t ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_not] at hcon
  have htan : ∀ t₀ ∈ I, ∃ t ∈ I, t < t₀ ∧ ∀ x ∈ leaf (U \ Γ) s t,
      fderiv ℝ s x (cross (B x) (gradient (strengthSq B) x)) = 0 := by
    intro t₀ ht₀
    obtain ⟨t, ht, htt₀, hA⟩ := hcon t₀ ht₀
    refine ⟨t, ht, htt₀, fun x hx => ?_⟩
    have hid := pairing_mul_add_speed_mul hK hx.1
    rw [hx.2, hA, zero_mul, zero_add] at hid
    have ha : a t ≠ 0 := (hK.no_common_zero t ht).resolve_left (not_not.2 hA)
    exact (mul_eq_zero.1 hid).resolve_left ha
  have hcross :=
    cross_field_eq_zero_of_tangent_leaves h (contDiffOn_strength_drift h).continuousOn htan
  obtain ⟨x, hx, hκ⟩ := exists_curved_on_axis h.axis
    (fun y hy => differentiableAt_field h (h.axis.1 hy))
    (fun y hy => h.equilibrium.nonzero y (h.axis.1 hy))
  have hxU := h.axis.1 hx
  exact cross_drift_field_ne_zero (differentiableAt_field h hxU) (h.equilibrium.nonzero x hxU)
    (h.equilibrium.balance x hxU) (pressure_critical_on_axis h x hx) (norm_pos_iff.1 hκ)
    (hcross x hx)

end Axial

end QS
