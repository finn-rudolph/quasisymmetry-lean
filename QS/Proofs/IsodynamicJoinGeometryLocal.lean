module

public import QS.Defs.FamilyTranslation
public import QS.Proofs.PropagateFlat
import QS.Proofs.IsodynamicJoinGeometryLeaf
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Local facts on the join leaf for `IsodynamicJoinGeometry`: Lagrange on a leaf, the derivatives of
`x = |R|²` and `ρ = |R|`, the normal derivative of a function constant on the leaves of a joint
family, and force balance as `DB B = ∇(p + F/2)`. -/

public section

namespace QS.IsodynamicJoin

open Set Filter Topology
open scoped ContDiff

/-- The radial vector `r⊥ = (y - o) - ⟨y - o, e⟩ e`. -/
@[expose] noncomputable def rperp (o e y : E3) : E3 := (y - o) - inner ℝ (y - o) e • e

theorem inner_rperp_self {o e : E3} (he : ‖e‖ = 1) (y : E3) :
    inner ℝ (rperp o e y) (rperp o e y) = ‖rotationField o e y‖ ^ 2 := by
  have he' := norm_sq_one he
  simp only [rperp, rotationField]
  generalize y - o = r
  simp only [inner_eq_sum3, norm_sq_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination
    ((r 0 * e 0 + r 1 * e 1 + r 2 * e 2) ^ 2 - (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2)) * he'

theorem inner_rperp_axis {o e : E3} (he : ‖e‖ = 1) (y : E3) : inner ℝ (rperp o e y) e = 0 := by
  rw [rperp, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp

theorem inner_rperp_rot (o e y : E3) : inner ℝ (rperp o e y) (rotationField o e y) = 0 := by
  have h1 : inner ℝ (y - o) (cross e (y - o)) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_right e (y - o)
  have h2 : inner ℝ e (cross e (y - o)) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_left e (y - o)
  rw [rperp, rotationField, inner_sub_left, inner_smul_left, h1, h2]; simp

theorem inner_rperp_eq {o e : E3} (y ξ : E3) :
    inner ℝ (rperp o e y) ξ = inner ℝ (y - o) ξ - inner ℝ (y - o) e * inner ℝ e ξ := by
  rw [rperp, inner_sub_left, inner_smul_left]; simp

/-- The rotation field is affine with linear part `e × ·`. -/
theorem hasFDerivAt_rot (o e y : E3) :
    HasFDerivAt (rotationField o e) (crossLeftCLM e) y := by
  have h : rotationField o e = fun y => crossLeftCLM e (y - o) :=
    funext (rotationField_eq_crossLeftCLM o e)
  rw [h]
  have := (crossLeftCLM e).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)
  rw [ContinuousLinearMap.comp_id] at this
  exact this

theorem fderiv_rot_apply (o e y ξ : E3) : fderiv ℝ (rotationField o e) y ξ = cross e ξ := by
  rw [(hasFDerivAt_rot o e y).fderiv, crossLeftCLM_apply]

/-- `x = |R|²` has derivative `2 ⟨r⊥, ·⟩`. -/
theorem hasFDerivAt_x (o e y : E3) :
    HasFDerivAt (fun y => ‖rotationField o e y‖ ^ 2)
      (2 • (innerSL ℝ (rotationField o e y)).comp (crossLeftCLM e)) y :=
  (hasFDerivAt_rot o e y).norm_sq

theorem fderiv_x_apply {o e : E3} (he : ‖e‖ = 1) (y ξ : E3) :
    fderiv ℝ (fun y => ‖rotationField o e y‖ ^ 2) y ξ = 2 * inner ℝ (rperp o e y) ξ := by
  rw [(hasFDerivAt_x o e y).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    crossLeftCLM_apply]
  rw [rotationField, inner_cross_cross_unit he, inner_rperp_eq, real_inner_comm ξ e]
  ring

theorem differentiableAt_x (o e y : E3) :
    DifferentiableAt ℝ (fun y => ‖rotationField o e y‖ ^ 2) y :=
  (hasFDerivAt_x o e y).differentiableAt

/-- `ρ = |R|` has derivative `⟨r⊥, ·⟩ / ρ` off the axis. -/
theorem hasFDerivAt_rho {o e y : E3} (hR : rotationField o e y ≠ 0) :
    HasFDerivAt (fun y => ‖rotationField o e y‖)
      ((1 / (2 * √(‖rotationField o e y‖ ^ 2))) •
        (2 • (innerSL ℝ (rotationField o e y)).comp (crossLeftCLM e))) y := by
  have h : (fun y => ‖rotationField o e y‖) = fun y => √(‖rotationField o e y‖ ^ 2) := by
    funext y; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [h]
  exact (hasFDerivAt_x o e y).sqrt (by positivity)

theorem fderiv_rho_apply {o e : E3} (he : ‖e‖ = 1) {y : E3} (hR : rotationField o e y ≠ 0)
    (ξ : E3) :
    fderiv ℝ (fun y => ‖rotationField o e y‖) y ξ =
      inner ℝ (rperp o e y) ξ / ‖rotationField o e y‖ := by
  have hpos : 0 < ‖rotationField o e y‖ := norm_pos_iff.2 hR
  rw [(hasFDerivAt_rho hR).fderiv]
  have h2 := fderiv_x_apply (o := o) he y ξ
  rw [(hasFDerivAt_x o e y).fderiv] at h2
  rw [smul_apply, h2, Real.sqrt_sq (norm_nonneg _), smul_eq_mul]
  field_simp

theorem differentiableAt_rho {o e y : E3} (hR : rotationField o e y ≠ 0) :
    DifferentiableAt ℝ (fun y => ‖rotationField o e y‖) y :=
  (hasFDerivAt_rho hR).differentiableAt

/-! ### Lagrange on a leaf -/

theorem chart_mem {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {X : ℝ × ℝ → E3}
    (hX : IsJointChart (leaf V s t) B s X) (u : ℝ × ℝ) : X u ∈ leaf V s t := by
  rw [← hX.range_eq]; exact mem_range_self u

theorem chart_surj {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {X : ℝ × ℝ → E3}
    (hX : IsJointChart (leaf V s t) B s X) {y : E3} (hy : y ∈ leaf V s t) : ∃ u, X u = y := by
  rw [← hX.range_eq] at hy; exact hy

theorem diffAt_of_smooth {V : Set E3} (hV : IsOpen V) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E3 → F} (hf : ContDiffOn ℝ ∞ f V) {y : E3} (hy : y ∈ V) :
    DifferentiableAt ℝ f y :=
  (hf.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)

/-- Lagrange on a leaf with a joint chart: at a maximum or minimum over the leaf, the derivative
vanishes on `∇s^⊥`. -/
theorem lagrange {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {X : ℝ × ℝ → E3}
    (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V) (hreg : ∀ x ∈ V, gradient s x ≠ 0)
    (hX : IsJointChart (leaf V s t) B s X) {f : E3 → ℝ} {y : E3} (hy : y ∈ leaf V s t)
    (hf : DifferentiableAt ℝ f y)
    (hext : (∀ y' ∈ leaf V s t, f y' ≤ f y) ∨ (∀ y' ∈ leaf V s t, f y ≤ f y'))
    {ξ : E3} (hξ : inner ℝ (gradient s y) ξ = 0) : fderiv ℝ f y ξ = 0 := by
  obtain ⟨u, rfl⟩ := chart_surj hX hy
  have hXd : DifferentiableAt ℝ X u := hX.contDiff.differentiable (by simp) u
  have hsd : DifferentiableAt ℝ s (X u) := diffAt_of_smooth hV hs hy.1
  have hext' : IsLocalExtr (f ∘ X) u := by
    rcases hext with h | h
    · exact Or.inr (Filter.Eventually.of_forall fun u' => h _ (chart_mem hX u'))
    · exact Or.inl (Filter.Eventually.of_forall fun u' => h _ (chart_mem hX u'))
  exact fderiv_eq_zero_of_extr hXd (hX.immersion u) hsd (fun u' => (chart_mem hX u').2)
    (hreg _ hy.1) hf hext' hξ

theorem lagrange_const {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {X : ℝ × ℝ → E3}
    (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V) (hreg : ∀ x ∈ V, gradient s x ≠ 0)
    (hX : IsJointChart (leaf V s t) B s X) {f : E3 → ℝ} {y : E3} (hy : y ∈ leaf V s t)
    (hf : DifferentiableAt ℝ f y) (hc : ∀ y' ∈ leaf V s t, f y' = f y)
    {ξ : E3} (hξ : inner ℝ (gradient s y) ξ = 0) : fderiv ℝ f y ξ = 0 :=
  lagrange hV hs hreg hX hy hf (Or.inl fun y' hy' => (hc y' hy').le) hξ

theorem gradient_eq_smul_of_const {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ}
    {X : ℝ × ℝ → E3} (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V)
    (hreg : ∀ x ∈ V, gradient s x ≠ 0) (hX : IsJointChart (leaf V s t) B s X) {f : E3 → ℝ}
    {y : E3} (hy : y ∈ leaf V s t) (hf : DifferentiableAt ℝ f y)
    (hc : ∀ y' ∈ leaf V s t, f y' = f y) :
    gradient f y = (inner ℝ (gradient f y) (gradient s y) / ‖gradient s y‖ ^ 2) • gradient s y := by
  apply eq_smul_of_perp (hreg y hy.1)
  intro ξ hξ
  rw [← fderiv_eq_inner_gradient]
  exact lagrange_const hV hs hreg hX hy hf hc hξ

/-! ### Normal derivatives along a joint family -/

/-- A smooth function constant on the leaf at `t₀`, whose label derivative along the family is
independent of the angles, has gradient `λ ∇s` on the leaf with one constant `λ`. -/
theorem gradient_eq_deriv_smul {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {t₀ : ℝ} (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V)
    (hreg : ∀ x ∈ V, gradient s x ≠ 0) (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hfam : IsJointFamily V B s I X) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    (hconst : ∀ u u' : ℝ × ℝ, f (X t₀ u) = f (X t₀ u'))
    (hder : ∀ u u' : ℝ × ℝ,
      deriv (fun t => f (X t u)) t₀ = deriv (fun t => f (X t u')) t₀) :
    ∀ y ∈ leaf V s t₀, gradient f y = deriv (fun t => f (X t 0)) t₀ • gradient s y := by
  intro y hy
  have hX := hfam.chart t₀ ht₀
  obtain ⟨u, rfl⟩ := chart_surj hX hy
  -- the curve t ↦ X t u
  have hU : DifferentiableAt ℝ (Function.uncurry X) (t₀, u) :=
    (hfam.smooth.contDiffAt (prod_mem_nhds (hI.mem_nhds ht₀) univ_mem)).differentiableAt
      (by simp)
  have hpair : HasDerivAt (fun t : ℝ => (t, u)) ((1 : ℝ), (0 : ℝ × ℝ)) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ u)
  have hγ0 := hU.hasFDerivAt.comp_hasDerivAt t₀ hpair
  have hγ : HasDerivAt (fun t => X t u) (fderiv ℝ (Function.uncurry X) (t₀, u) (1, 0)) t₀ :=
    hγ0
  set γ' := fderiv ℝ (Function.uncurry X) (t₀, u) (1, 0)
  have hfd : DifferentiableAt ℝ f (X t₀ u) := diffAt_of_smooth hV hf hy.1
  have hsd : DifferentiableAt ℝ s (X t₀ u) := diffAt_of_smooth hV hs hy.1
  have hf' : HasDerivAt (fun t => f (X t u)) (fderiv ℝ f (X t₀ u) γ') t₀ :=
    hfd.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hs' : HasDerivAt (fun t => s (X t u)) (fderiv ℝ s (X t₀ u) γ') t₀ :=
    hsd.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hs1 : HasDerivAt (fun t => s (X t u)) 1 t₀ := by
    have hev : (fun t => s (X t u)) =ᶠ[𝓝 t₀] id := by
      filter_upwards [hI.mem_nhds ht₀] with t ht
      exact (chart_mem (hfam.chart t ht) u).2
    exact (hasDerivAt_id t₀).congr_of_eventuallyEq hev
  have hone : inner ℝ (gradient s (X t₀ u)) γ' = 1 := by
    rw [← fderiv_eq_inner_gradient]; exact hs'.unique hs1
  have hgrad := gradient_eq_smul_of_const hV hs hreg hX hy hfd
    (fun y' hy' => by
      obtain ⟨u', rfl⟩ := chart_surj hX hy'
      exact hconst u' u)
  set c := inner ℝ (gradient f (X t₀ u)) (gradient s (X t₀ u)) / ‖gradient s (X t₀ u)‖ ^ 2
  have hc : deriv (fun t => f (X t u)) t₀ = c := by
    rw [hf'.deriv, fderiv_eq_inner_gradient, hgrad, inner_smul_left, hone]; simp
  rw [hgrad, ← hc, hder u 0]

/-- The normal derivative of a function constant on the join, with a constant factor. -/
theorem exists_gradient_const {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {t₀ : ℝ} (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V)
    (hreg : ∀ x ∈ V, gradient s x ≠ 0) (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hfam : IsJointFamily V B s I X) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    (hconst : ∀ u u' : ℝ × ℝ, f (X t₀ u) = f (X t₀ u'))
    (hder : ∀ u u' : ℝ × ℝ,
      deriv (fun t => f (X t u)) t₀ = deriv (fun t => f (X t u')) t₀) :
    ∃ l : ℝ, ∀ y ∈ leaf V s t₀, gradient f y = l • gradient s y :=
  ⟨_, gradient_eq_deriv_smul hV hs hreg hI ht₀ hfam hf hconst hder⟩

/-! ### Force balance -/

/-- `DB B = ∇(p + F/2)` from `curl B × B = ∇p`. -/
theorem accel_eq {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} (hV : IsOpen V)
    (hB : ContDiffOn ℝ ∞ B V) (hp : ContDiffOn ℝ ∞ p V)
    (hbal : ∀ x ∈ V, cross (curl B x) (B x) = gradient p x) {y : E3} (hy : y ∈ V) (w : E3) :
    inner ℝ (fderiv ℝ B y (B y)) w = fderiv ℝ (fun a => p a + strengthSq B a / 2) y w := by
  have hBd : DifferentiableAt ℝ B y := diffAt_of_smooth hV hB hy
  have hpd : DifferentiableAt ℝ p y := diffAt_of_smooth hV hp hy
  have hFd : HasFDerivAt (strengthSq B) (2 • (innerSL ℝ (B y)).comp (fderiv ℝ B y)) y :=
    hBd.hasFDerivAt.norm_sq
  have e : (fun a => p a + strengthSq B a / 2) = fun a => p a + (1 / 2 : ℝ) * strengthSq B a := by
    funext a; ring
  have hH : HasFDerivAt (fun a => p a + (1 / 2 : ℝ) * strengthSq B a) _ y :=
    hpd.hasFDerivAt.add (hFd.const_mul (1 / 2 : ℝ))
  rw [e, hH.fderiv]
  have hanti := inner_fderiv_sub_inner_fderiv B y (B y) w
  rw [hbal y hy, ← fderiv_eq_inner_gradient] at hanti
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, two_smul]
  rw [real_inner_comm (B y) (fderiv ℝ B y w)] at hanti
  linarith

section Leaf

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {o e : E3} {t₀ : ℝ}

/-- At the highest point of the leaf along `e`, `r⊥ ⊥ ∇s`. -/
theorem top_point (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V)
    (hreg : ∀ x ∈ V, gradient s x ≠ 0)
    {X₀ : ℝ × ℝ → E3} (hX : IsJointChart (leaf V s t₀) B s X₀) (hcpt : IsCompact (leaf V s t₀))
    (he : ‖e‖ = 1) :
    ∃ y ∈ leaf V s t₀, inner ℝ (rperp o e y) (gradient s y) = 0 := by
  let z := fun y : E3 => inner ℝ e (y - o)
  have hz : ∀ y, HasFDerivAt z (innerSL ℝ e) y := by
    intro y
    have := (innerSL ℝ e).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  have hzc : Continuous z := by fun_prop
  obtain ⟨y, hy, hmax⟩ := hcpt.exists_isMaxOn ⟨X₀ 0, chart_mem hX 0⟩ hzc.continuousOn
  refine ⟨y, hy, ?_⟩
  have hperp : ∀ ξ, inner ℝ (gradient s y) ξ = 0 → inner ℝ e ξ = 0 := by
    intro ξ hξ
    have := lagrange hV hs hreg hX hy (hz y).differentiableAt (Or.inl fun y' hy' => hmax hy') hξ
    rwa [(hz y).fderiv, innerSL_apply_apply] at this
  have he' := eq_smul_of_perp (hreg y hy.1) hperp
  have hrp := inner_rperp_axis (o := o) he y
  have h3 := congrArg (fun v => inner ℝ (rperp o e y) v) he'
  rw [hrp, inner_smul_right] at h3
  have hc : inner ℝ e (gradient s y) / ‖gradient s y‖ ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at he'
    have : ‖e‖ = 0 := by rw [he']; simp
    rw [he] at this; exact one_ne_zero this
  exact (mul_eq_zero.1 h3.symm).resolve_left hc

/-- Off the axis, `ρ²` is not constant on a compact leaf. -/
theorem x_not_const (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V)
    (hreg : ∀ x ∈ V, gradient s x ≠ 0)
    {X₀ : ℝ × ℝ → E3} (hX : IsJointChart (leaf V s t₀) B s X₀) (hcpt : IsCompact (leaf V s t₀))
    (he : ‖e‖ = 1) (hR : ∀ y ∈ leaf V s t₀, rotationField o e y ≠ 0) (c : ℝ) :
    ¬ ∀ y ∈ leaf V s t₀, ‖rotationField o e y‖ ^ 2 = c := by
  intro hc
  obtain ⟨y, hy, htop⟩ := top_point (o := o) hV hs hreg hX hcpt he
  have hperp : ∀ ξ, inner ℝ (gradient s y) ξ = 0 → inner ℝ (rperp o e y) ξ = 0 := by
    intro ξ hξ
    have := lagrange_const hV hs hreg hX hy (differentiableAt_x o e y)
      (fun y' hy' => by
        show ‖rotationField o e y'‖ ^ 2 = ‖rotationField o e y‖ ^ 2
        rw [hc y' hy', hc y hy]) hξ
    rw [fderiv_x_apply he] at this
    linarith
  have h1 := eq_smul_of_perp (hreg y hy.1) hperp
  have h3 : inner ℝ (rperp o e y) (rperp o e y) = 0 := by
    have := congrArg (fun v => inner ℝ v (rperp o e y)) h1
    rw [this, inner_smul_left, real_inner_comm (rperp o e y) (gradient s y), htop]; simp
  rw [inner_rperp_self he] at h3
  exact hR y hy (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3))

end Leaf

end QS.IsodynamicJoin
