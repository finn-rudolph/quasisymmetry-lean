module

public import QS.Proofs.FlatFrontierProductChart
public import QS.Defs.AngularAction
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.ZeroJoinFrame
import QS.Proofs.ZeroJoinReference
import QS.Proofs.PropagateFlow
import QS.Lib.FrenetCross
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Hom.Set

/-! The meridian `γ₀` of the join by arclength in a fixed half-plane (`exists_meridian`), from a
torus chart `Y` of the join on which the rotations are the translations by `v (N, M)`,
`(M, N)` coprime. We construct `γ₀ : ℝ/Lℤ → S₀ ∩ Π₀` as follows.

* `exists_unimodular`, `sameAngle_unimodular`: `j` with `j₁ M - j₂ N = 1`; in the angles
  `Λ(σ, v) = σ j + v (N, M)` the chart `Y ∘ Λ` has fibers `2πℤ × 2πℤ` and the rotation `T_w`
  is `v ↦ v + w`.
* `exists_azimuth`: for `c₀(σ) = Y(σ j)`, a smooth angle `θ` (`θ' = -⟨R, c₀'⟩/|R|²`) with
  `T_θ c₀` in the open half-plane through `a` (`halfPlane_of_angle`: zero angular speed, and
  `ray_of_wronskian` for the plane curve of its coordinates).
* `c = T_θ c₀ = Y ∘ Λ(σ, θ(σ))` is regular (`Y` an immersion, `j`, `(N, M)` independent) and
  `2π`-periodic: `c(σ + 2π)` lies on the orbit of `c(σ)` and in the same open half-plane
  (`rotatePoint_eq_of_halfPlane`).
* `exists_arclength`: the inverse `g` of `s = ∫|c'|` is smooth
  (`Homeomorph.contDiff_symm_deriv`), `γ₀ = c ∘ g` has unit speed, and `g m ≡ g m' (2π)` iff
  `m ≡ m' (L)`. -/

public section

namespace QS.FlatFrontierChart

open Set Filter Topology
open scoped ContDiff

/-- On a set `S ⊆ V` kept by the action, where its generator is the rotation field, the action
is the rotation (uniqueness for `x' = R x`; as `ZeroJoinTorus.flow_eq_rotatePoint_on_leaf`,
with the invariance of `S` given). -/
theorem flow_eq_rotatePoint_of_mem {V S : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {o e : E3}
    (act : IsFreeCircleAction V Φ K) (he : ‖e‖ = 1) (hSV : S ⊆ V)
    (hK : EqOn K (rotationField o e) S) (hmem : ∀ x ∈ S, ∀ v : ℝ, Φ v x ∈ S) :
    ∀ x ∈ S, ∀ v : ℝ, Φ v x = rotatePoint o e v x := by
  intro x hx
  have := ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
    (K := ‖crossLeftCLM e‖₊) (t₀ := 0) (f := fun w => Φ w x) (g := fun w => rotatePoint o e w x)
    (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
    (fun t => ⟨by rw [← hK (hmem x hx t)]; exact act.velocity x (hSV hx) t, trivial⟩)
    (fun t => ⟨hasDerivAt_rotatePoint he x t, trivial⟩)
    (by simp only [act.zero x (hSV hx), rotatePoint_zero])
  exact fun v => congrFun this v

/-! ### Rotations -/

theorem inner_rotateVector {e : E3} (he : ‖e‖ = 1) (φ : ℝ) (y z : E3) :
    inner ℝ (rotateVector e φ y) (rotateVector e φ z) = inner ℝ y z := by
  rw [inner_rotateVector_left, rotateVector_neg_rotateVector he]

/-- The derivative of `t ↦ T_{φ(t)} x(t)`. -/
theorem hasDerivAt_rotatePoint_curve {o e : E3} (he : ‖e‖ = 1) {x : ℝ → E3} {φ : ℝ → ℝ}
    {x' : E3} {φ' σ : ℝ} (hx : HasDerivAt x x' σ) (hφ : HasDerivAt φ φ' σ) :
    HasDerivAt (fun t => rotatePoint o e (φ t) (x t))
      (rotateVector e (φ σ) x' + φ' • rotationField o e (rotatePoint o e (φ σ) (x σ))) σ := by
  set P : E3 × ℝ → E3 := fun q => rotatePoint o e q.2 q.1 with hP
  have hPd : Differentiable ℝ P := (contDiff_rotatePoint_uncurry o e).differentiable (by simp)
  set D := fderiv ℝ P (x σ, φ σ) with hD
  have h1 : ∀ ξ : E3, D (ξ, 0) = rotateVector e (φ σ) ξ := by
    intro ξ
    have hl : HasFDerivAt (fun y : E3 => P (y, φ σ))
        (D.comp ((ContinuousLinearMap.id ℝ E3).prod 0)) (x σ) :=
      (hPd _).hasFDerivAt.comp (x σ) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
    have h2 : HasFDerivAt (fun y : E3 => P (y, φ σ)) (rotateCLM e (φ σ)) (x σ) :=
      hasFDerivAt_rotatePoint o e (φ σ) (x σ)
    have := congrArg (fun L : E3 →L[ℝ] E3 => L ξ) (hl.unique h2)
    simpa [rotateCLM_apply] using this
  have h3 : D (0, 1) = rotationField o e (rotatePoint o e (φ σ) (x σ)) := by
    have hl : HasDerivAt (fun t : ℝ => P (x σ, t)) (D (0, 1)) (φ σ) := by
      have := (hPd (x σ, φ σ)).hasFDerivAt.comp_hasDerivAt (φ σ)
        (HasDerivAt.prodMk (hasDerivAt_const (φ σ) (x σ)) (hasDerivAt_id (φ σ)))
      exact this
    exact hl.unique (hasDerivAt_rotatePoint he (x σ) (φ σ))
  have hc := (hPd (x σ, φ σ)).hasFDerivAt.comp_hasDerivAt σ (HasDerivAt.prodMk hx hφ)
  have : ((x', φ') : E3 × ℝ) = (x', 0) + φ' • ((0 : E3), (1 : ℝ)) := by ext <;> simp
  have hval : D (x', φ') =
      rotateVector e (φ σ) x' + φ' • rotationField o e (rotatePoint o e (φ σ) (x σ)) := by
    rw [this, map_add, map_smul, h1, h3]
  rw [← hval]
  exact hc

/-- A rotation keeping a point of the open half-plane through `a` in it fixes the point. -/
theorem rotatePoint_eq_of_halfPlane {o e a : E3} (he : ‖e‖ = 1) (ha : ‖a‖ = 1)
    (hae : inner ℝ a e = 0) {x : E3} {δ r z r' z' : ℝ} (hr : 0 < r)
    (hx : x = o + r • a + z • e) (hr' : 0 < r')
    (hy : rotatePoint o e δ x = o + r' • a + z' • e) : rotatePoint o e δ x = x := by
  set b := cross e a with hb
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have haa : inner ℝ a a = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hab : inner ℝ a b = 0 := by rw [real_inner_comm, hb]; exact inner_cross_self_right e a
  have heb : inner ℝ e b = 0 := by rw [real_inner_comm, hb]; exact inner_cross_self_left e a
  have hbb : inner ℝ b b = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hb, norm_cross_sq_eq, he, ha, real_inner_comm, hae]; ring
  have hea : inner ℝ e a = 0 := by rw [real_inner_comm]; exact hae
  have hrot : rotatePoint o e δ x - o =
      (r * Real.cos δ) • a + (r * Real.sin δ) • b + (z : ℝ) • e := by
    rw [rotatePoint, hx, add_sub_cancel_left, add_assoc, add_sub_cancel_left, rotateVector,
      cross_add_right', cross_smul_right', cross_smul_right', cross_self_eq_zero, smul_zero,
      add_zero, inner_add_left, inner_smul_left, inner_smul_left, hae, hee, ← hb]
    simp only [RCLike.conj_to_real]
    module
  have h2 : rotatePoint o e δ x - o = r' • a + z' • e := by rw [hy]; abel
  have hs : r * Real.sin δ = 0 := by
    have := congrArg (fun v => inner ℝ v b) (hrot.symm.trans h2)
    simp only [inner_add_left, inner_smul_left, hab, hbb, heb, RCLike.conj_to_real] at this
    linarith
  have hc : r * Real.cos δ = r' := by
    have := congrArg (fun v => inner ℝ v a) (hrot.symm.trans h2)
    simp only [inner_add_left, inner_smul_left, haa, real_inner_comm a b, hab, hea,
      RCLike.conj_to_real] at this
    linarith
  have hsin : Real.sin δ = 0 := by
    rcases mul_eq_zero.1 hs with h | h
    · linarith
    · exact h
  have hcos : Real.cos δ = 1 := by
    have hpos : 0 < Real.cos δ := by
      by_contra hle
      push Not at hle
      nlinarith
    have := Real.sin_sq_add_cos_sq δ
    rw [hsin] at this
    nlinarith
  simp [rotatePoint, rotateVector, hcos, hsin]

/-! ### The half-plane argument -/

/-- A plane curve `(p, q)` avoiding the origin with zero angular speed `p q' - q p' = 0` stays
on the ray through its starting point `(p 0, 0)`, `p 0 > 0`. -/
theorem ray_of_wronskian {p q p' q' : ℝ → ℝ} (hp : ∀ σ, HasDerivAt p (p' σ) σ)
    (hq : ∀ σ, HasDerivAt q (q' σ) σ) (hw : ∀ σ, p σ * q' σ - q σ * p' σ = 0)
    (hne : ∀ σ, p σ ^ 2 + q σ ^ 2 ≠ 0) (hq0 : q 0 = 0) (hp0 : 0 < p 0) :
    ∀ σ, q σ = 0 ∧ 0 < p σ := by
  have hne' : ∀ σ, p σ * p σ + q σ * q σ ≠ 0 := fun σ => by
    have := hne σ; rwa [sq, sq] at this
  set g : ℝ → ℝ := fun t => q t * q t / (p t * p t + q t * q t) with hg
  have hgd : ∀ σ, HasDerivAt g 0 σ := by
    intro σ
    have h := ((hq σ).mul (hq σ)).div (((hp σ).mul (hp σ)).add ((hq σ).mul (hq σ))) (hne' σ)
    convert h using 1
    rw [eq_comm, div_eq_zero_iff]
    left
    simp only [Pi.mul_apply, Pi.add_apply]
    linear_combination (2 * q σ * p σ) * hw σ
  have hgc : ∀ σ, g σ = g 0 := fun σ =>
    is_const_of_deriv_eq_zero (fun t => (hgd t).differentiableAt) (fun t => (hgd t).deriv) σ 0
  have hq_all : ∀ σ, q σ = 0 := by
    intro σ
    have h1 := hgc σ
    simp only [hg, hq0, mul_zero, zero_div] at h1
    rcases div_eq_zero_iff.1 h1 with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h (hne' σ)
  have hp_ne : ∀ σ, p σ ≠ 0 := fun σ h => hne σ (by rw [h, hq_all σ]; ring)
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun σ => (hp σ).continuousAt
  refine fun σ => ⟨hq_all σ, ?_⟩
  by_contra hle
  push Not at hle
  rcases le_total 0 σ with h | h
  · obtain ⟨c, -, hc⟩ := intermediate_value_Icc' h hpc.continuousOn ⟨hle, hp0.le⟩
    exact hp_ne c hc
  · obtain ⟨c, -, hc⟩ := intermediate_value_Icc h hpc.continuousOn ⟨hle, hp0.le⟩
    exact hp_ne c hc

/-- The orthonormal frame `a, e × a, e` for unit `a ⊥ e`. -/
theorem frame_facts {e a : E3} (he : ‖e‖ = 1) (ha : ‖a‖ = 1) (hae : inner ℝ a e = 0) :
    ‖cross e a‖ = 1 ∧ inner ℝ a (cross e a) = 0 ∧ inner ℝ (cross e a) e = 0 ∧
      cross e (cross e a) = -a ∧
      ∀ v : E3, v = inner ℝ v a • a + inner ℝ v (cross e a) • cross e a + inner ℝ v e • e := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hea : inner ℝ e a = 0 := by rw [real_inner_comm]; exact hae
  have hbn : ‖cross e a‖ = 1 := by
    have h := norm_cross_sq_eq e a
    rw [he, ha, hea] at h
    have h' : ‖cross e a‖ ^ 2 = 1 := by rw [h]; ring
    have := norm_nonneg (cross e a)
    nlinarith
  have hab : inner ℝ a (cross e a) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_right e a
  have hcab : cross a (cross e a) = e := by
    rw [cross_cross_eq, real_inner_self_eq_norm_sq, ha, hae]; simp
  refine ⟨hbn, hab, inner_cross_self_left e a, ?_, fun v => ?_⟩
  · rw [cross_cross_eq, hea, hee]; simp
  · have := eq_frame_sum ha hbn hab v; rwa [hcab] at this

/-- The half-plane through a point off the axis. -/
theorem exists_halfPlane {o e : E3} (he : ‖e‖ = 1) {x : E3} (hx : rotationField o e x ≠ 0) :
    ∃ a : E3, ‖a‖ = 1 ∧ inner ℝ a e = 0 ∧ ∃ r z : ℝ, 0 < r ∧ x - o = r • a + z • e := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = x - o := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x₀ - inner ℝ x₀ e • e := ⟨_, rfl⟩
  have hwe : inner ℝ w e = 0 := by
    rw [hw, inner_sub_left, real_inner_smul_left, hee]; ring
  have hw0 : w ≠ 0 := by
    intro h0
    apply hx
    have : x₀ = inner ℝ x₀ e • e := by rw [hw] at h0; exact sub_eq_zero.1 h0
    rw [rotationField, ← hx₀, this, cross_smul_right', cross_self_eq_zero, smul_zero]
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn],
    by rw [real_inner_smul_left, hwe, mul_zero], ‖w‖, inner ℝ x₀ e, norm_pos_iff.2 hw0, ?_⟩
  rw [← hx₀, smul_smul, mul_inv_cancel₀ hwn, one_smul, hw]; abel

/-- **The half-plane is kept** by `h = T_θ c₀` when `θ' |R|² + ⟨R, c₀'⟩ = 0` (zero angular
speed of `h`), if `h(0)` lies in the open half-plane through `a`. -/
theorem halfPlane_of_angle {o e a : E3} (he : ‖e‖ = 1) (ha : ‖a‖ = 1) (hae : inner ℝ a e = 0)
    {c₀ : ℝ → E3} (hc : ContDiff ℝ ∞ c₀) (hax : ∀ σ, rotationField o e (c₀ σ) ≠ 0)
    {θ θ' : ℝ → ℝ} (hθd : ∀ σ, HasDerivAt θ (θ' σ) σ)
    (hθ' : ∀ σ, θ' σ * ‖rotationField o e (c₀ σ)‖ ^ 2 +
      inner ℝ (rotationField o e (c₀ σ)) (deriv c₀ σ) = 0)
    {r₀ z₀ : ℝ} (hr₀ : 0 < r₀) (h0 : rotatePoint o e (θ 0) (c₀ 0) - o = r₀ • a + z₀ • e) :
    ∀ σ, ∃ r z : ℝ, 0 < r ∧ rotatePoint o e (θ σ) (c₀ σ) = o + r • a + z • e := by
  obtain ⟨hbn, hab, hbe, heb, hframe⟩ := frame_facts he ha hae
  obtain ⟨b, hb⟩ : ∃ b, b = cross e a := ⟨_, rfl⟩
  rw [← hb] at hbn hab hbe heb hframe
  have hea : inner ℝ e a = 0 := by rw [real_inner_comm]; exact hae
  -- the curve `h = T_θ c₀` and its derivative
  obtain ⟨h, hh⟩ : ∃ h : ℝ → E3, h = fun σ => rotatePoint o e (θ σ) (c₀ σ) := ⟨_, rfl⟩
  have hcd' : ∀ σ, HasDerivAt c₀ (deriv c₀ σ) σ := fun σ =>
    (hc.differentiable (by simp) σ).hasDerivAt
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ → E3, h' = fun σ =>
      rotateVector e (θ σ) (deriv c₀ σ) + θ' σ • rotationField o e (h σ) := ⟨_, rfl⟩
  have hhd : ∀ σ, HasDerivAt h (h' σ) σ := fun σ => by
    have := hasDerivAt_rotatePoint_curve (o := o) he (hcd' σ) (hθd σ)
    rw [hh', hh]
    exact this
  have hR : ∀ σ, rotationField o e (h σ) = rotateVector e (θ σ) (rotationField o e (c₀ σ)) :=
    fun σ => by rw [hh]; exact rotationField_equivariant o e _ _
  have hzero : ∀ σ, inner ℝ (rotationField o e (h σ)) (h' σ) = 0 := by
    intro σ
    rw [hh']
    simp only
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hR,
      inner_rotateVector he, norm_rotateVector he]
    linarith [hθ' σ]
  -- the coordinates `p, q` in the frame
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun σ => inner ℝ (h σ - o) a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun σ => inner ℝ (h σ - o) b := ⟨_, rfl⟩
  have hpd : ∀ σ, HasDerivAt p (inner ℝ (h' σ) a) σ := fun σ => by
    have := ((hhd σ).sub_const o).inner ℝ (hasDerivAt_const σ a)
    rw [hp]; simpa using this
  have hqd : ∀ σ, HasDerivAt q (inner ℝ (h' σ) b) σ := fun σ => by
    have := ((hhd σ).sub_const o).inner ℝ (hasDerivAt_const σ b)
    rw [hq]; simpa using this
  have hRpq : ∀ σ, rotationField o e (h σ) = p σ • b - q σ • a := by
    intro σ
    rw [rotationField]
    conv_lhs => rw [hframe (h σ - o)]
    rw [cross_add_right', cross_add_right', cross_smul_right', cross_smul_right',
      cross_smul_right', ← hb, heb, cross_self_eq_zero, smul_zero, add_zero, smul_neg, hp, hq]
    abel
  have hwr : ∀ σ, p σ * inner ℝ (h' σ) b - q σ * inner ℝ (h' σ) a = 0 := by
    intro σ
    have := hzero σ
    rw [hRpq, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (h' σ) b, real_inner_comm (h' σ) a] at this
    exact this
  have hne : ∀ σ, p σ ^ 2 + q σ ^ 2 ≠ 0 := by
    intro σ h0
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (p σ)) (sq_nonneg (q σ))).1 h0
    have hp0 : p σ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
    have hq0 : q σ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    apply hax σ
    have := hRpq σ
    rw [hp0, hq0, zero_smul, zero_smul, sub_zero, hR] at this
    rw [← norm_eq_zero, ← norm_rotateVector he (θ σ), this, norm_zero]
  have hh0 : h 0 - o = r₀ • a + z₀ • e := by rw [hh]; exact h0
  have hq0 : q 0 = 0 := by
    rw [hq]; simp only
    rw [hh0, inner_add_left, real_inner_smul_left, real_inner_smul_left, hab,
      real_inner_comm b e, hbe]
    ring
  have hp0 : 0 < p 0 := by
    rw [hp]; simp only
    rw [hh0, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ha, hea]
    simp only [one_pow, mul_one, mul_zero, add_zero]
    exact hr₀
  have hray := ray_of_wronskian hpd hqd hwr hne hq0 hp0
  intro σ
  refine ⟨p σ, inner ℝ (h σ - o) e, (hray σ).2, ?_⟩
  have hfr := hframe (h σ - o)
  have hqσ : inner ℝ (h σ - o) b = 0 := by
    have := (hray σ).1; rw [hq] at this; exact this
  have hpσ : inner ℝ (h σ - o) a = p σ := by rw [hp]
  rw [hqσ, zero_smul, add_zero, hpσ] at hfr
  have hhσ : rotatePoint o e (θ σ) (c₀ σ) = h σ := by rw [hh]
  rw [hhσ]
  conv_lhs => rw [← sub_add_cancel (h σ) o, hfr]
  abel

/-- **The azimuth lift:** a smooth angle `θ` with `T_{θ(σ)} c₀(σ)` in a fixed open half-plane
through the axis, for a smooth curve `c₀` off the axis (`θ' = -⟨R, c₀'⟩/|R|²`). -/
theorem exists_azimuth {o e : E3} (he : ‖e‖ = 1) {c₀ : ℝ → E3} (hc : ContDiff ℝ ∞ c₀)
    (hax : ∀ σ, rotationField o e (c₀ σ) ≠ 0) :
    ∃ (a : E3) (θ : ℝ → ℝ), ‖a‖ = 1 ∧ inner ℝ a e = 0 ∧ ContDiff ℝ ∞ θ ∧
      ∀ σ, ∃ r z : ℝ, 0 < r ∧ rotatePoint o e (θ σ) (c₀ σ) = o + r • a + z • e := by
  obtain ⟨a, ha, hae, r₀, z₀, hr₀, h0⟩ := exists_halfPlane (o := o) he (hax 0)
  have hcd : ContDiff ℝ ∞ (deriv c₀) := (contDiff_infty_iff_deriv.1 hc).2
  have hRc : ContDiff ℝ ∞ fun σ => rotationField o e (c₀ σ) :=
    (contDiff_rotationField o e).comp hc
  obtain ⟨ang, hang_def⟩ : ∃ ang : ℝ → ℝ, ang = fun σ =>
      inner ℝ (rotationField o e (c₀ σ)) (deriv c₀ σ) / ‖rotationField o e (c₀ σ)‖ ^ 2 :=
    ⟨_, rfl⟩
  have hangs : ContDiff ℝ ∞ ang := by
    rw [hang_def]
    refine (hRc.inner ℝ hcd).div (hRc.norm_sq ℝ) fun σ => ?_
    exact pow_ne_zero _ (norm_ne_zero_iff.2 (hax σ))
  have hav : ∀ σ, (-ang σ) * ‖rotationField o e (c₀ σ)‖ ^ 2 +
      inner ℝ (rotationField o e (c₀ σ)) (deriv c₀ σ) = 0 := by
    intro σ
    have hRn : ‖rotationField o e (c₀ σ)‖ ≠ 0 := norm_ne_zero_iff.2 (hax σ)
    simp only [hang_def]
    field_simp
    ring
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, θ = fun σ => -∫ τ in (0 : ℝ)..σ, ang τ := ⟨_, rfl⟩
  have hθd : ∀ σ, HasDerivAt θ (-ang σ) σ := fun σ => by
    rw [hθ]; exact ((hangs.continuous.integral_hasStrictDerivAt 0 σ).hasDerivAt).neg
  have hθs : ContDiff ℝ ∞ θ := by
    refine contDiff_infty_iff_deriv.2 ⟨fun σ => (hθd σ).differentiableAt, ?_⟩
    have : deriv θ = fun σ => -ang σ := funext fun σ => (hθd σ).deriv
    rw [this]; exact hangs.neg
  have hθ0 : θ 0 = 0 := by rw [hθ]; simp
  have h0' : rotatePoint o e (θ 0) (c₀ 0) - o = r₀ • a + z₀ • e := by
    rw [hθ0, rotatePoint_zero]; exact h0
  exact ⟨a, θ, ha, hae, hθs, halfPlane_of_angle he ha hae hc hax hθd hav hr₀ h0'⟩

/-! ### Arclength -/

/-- **Arclength** of a smooth `2π`-periodic regular curve: the inverse `g` of `s = ∫|c'|`. -/
theorem exists_arclength {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (hc' : ∀ σ, deriv c σ ≠ 0)
    (hper : Function.Periodic c (2 * Real.pi)) :
    ∃ (L : ℝ) (g : ℝ → ℝ), 0 < L ∧ ContDiff ℝ ∞ g ∧ Function.Surjective g ∧
      (∀ m, ‖deriv (c ∘ g) m‖ = 1) ∧
      ∀ m m' : ℝ, SameAngle (g m) (g m') ↔ ∃ i : ℤ, m - m' = i * L := by
  set v : ℝ → ℝ := fun σ => ‖deriv c σ‖ with hv
  have hcd : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have hvs : ContDiff ℝ ∞ v :=
    contDiff_iff_contDiffAt.2 fun σ => hcd.contDiffAt.norm ℝ (hc' σ)
  have hvpos : ∀ σ, 0 < v σ := fun σ => norm_pos_iff.2 (hc' σ)
  have hdper : Function.Periodic (deriv c) (2 * Real.pi) := by
    intro σ
    have h1 : deriv (fun t => c (t + 2 * Real.pi)) σ = deriv c (σ + 2 * Real.pi) :=
      deriv_comp_add_const c (2 * Real.pi) σ
    have h2 : (fun t => c (t + 2 * Real.pi)) = c := funext hper
    rw [← h1, h2]
  have hvper : Function.Periodic v (2 * Real.pi) := fun σ => by simp only [hv, hdper σ]
  set s : ℝ → ℝ := fun σ => ∫ τ in (0 : ℝ)..σ, v τ with hs
  have hsd : ∀ σ, HasDerivAt s (v σ) σ := fun σ =>
    (hvs.continuous.integral_hasStrictDerivAt 0 σ).hasDerivAt
  have hss : ContDiff ℝ ∞ s := by
    refine contDiff_infty_iff_deriv.2 ⟨fun σ => (hsd σ).differentiableAt, ?_⟩
    have : deriv s = v := funext fun σ => (hsd σ).deriv
    rw [this]; exact hvs
  have hmono : StrictMono s :=
    strictMono_of_deriv_pos fun σ => by rw [(hsd σ).deriv]; exact hvpos σ
  have hs0 : s 0 = 0 := by simp [hs]
  set L := s (2 * Real.pi) with hL_def
  have hL : 0 < L := by
    have := hmono Real.two_pi_pos
    rwa [hs0] at this
  have hshift : ∀ σ, s (σ + 2 * Real.pi) = s σ + L := by
    intro σ
    have hi : ∀ a b : ℝ, IntervalIntegrable v MeasureTheory.volume a b := fun a b =>
      hvs.continuous.intervalIntegrable a b
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 σ) (hi σ (σ + 2 * Real.pi))
    have h2 := hvper.intervalIntegral_add_eq σ 0
    rw [zero_add] at h2
    simp only [hs, hL_def]
    rw [← h1, h2]
  have hshiftZ : ∀ σ (i : ℤ), s (σ + i * (2 * Real.pi)) = s σ + i * L := by
    set g₀ : ℝ → ℝ := fun σ => s σ - σ * (L / (2 * Real.pi)) with hg₀
    have hπ : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    have hg₀p : Function.Periodic g₀ (2 * Real.pi) := by
      intro σ
      have hc : (2 * Real.pi) * (L / (2 * Real.pi)) = L := mul_div_cancel₀ L hπ
      simp only [hg₀, hshift]
      rw [add_mul, hc]
      ring
    intro σ i
    have := (hg₀p.int_mul i) σ
    have hc : (i * (2 * Real.pi)) * (L / (2 * Real.pi)) = i * L := by
      rw [mul_assoc, mul_div_cancel₀ L hπ]
    simp only [hg₀] at this
    rw [add_mul, hc] at this
    linarith
  have hsurj : Function.Surjective s := by
    refine hss.continuous.surjective ?_ ?_
    · refine tendsto_atTop_atTop_of_monotone hmono.monotone fun b => ?_
      refine ⟨(⌈b / L⌉ : ℤ) * (2 * Real.pi), ?_⟩
      have := hshiftZ 0 ⌈b / L⌉
      rw [zero_add, hs0, zero_add] at this
      rw [this]
      have h1 := Int.le_ceil (b / L)
      have h2 : b / L * L = b := div_mul_cancel₀ b hL.ne'
      nlinarith
    · refine tendsto_atBot_atBot_of_monotone hmono.monotone fun b => ?_
      refine ⟨(⌊b / L⌋ : ℤ) * (2 * Real.pi), ?_⟩
      have := hshiftZ 0 ⌊b / L⌋
      rw [zero_add, hs0, zero_add] at this
      rw [this]
      have h1 := Int.floor_le (b / L)
      have h2 : b / L * L = b := div_mul_cancel₀ b hL.ne'
      nlinarith
  set E := StrictMono.orderIsoOfSurjective s hmono hsurj with hE
  set g : ℝ → ℝ := fun m => E.symm m with hg
  have hsg : ∀ m, s (g m) = m := fun m =>
    StrictMono.orderIsoOfSurjective_self_symm_apply s hmono hsurj m
  have hgs : ∀ σ, g (s σ) = σ := fun σ =>
    StrictMono.orderIsoOfSurjective_symm_apply_self s hmono hsurj σ
  have hgsm : ContDiff ℝ ∞ g := by
    have := Homeomorph.contDiff_symm_deriv (f := E.toHomeomorph) (f' := v)
      (fun σ => (hvpos σ).ne') (fun σ => hsd σ) hss
    exact this
  have hgd : ∀ m, HasDerivAt g (deriv g m) m := fun m =>
    (hgsm.differentiable (by simp) m).hasDerivAt
  have hg' : ∀ m, v (g m) * deriv g m = 1 := by
    intro m
    have h1 := (hsd (g m)).comp m (hgd m)
    have h2 : HasDerivAt (s ∘ g) 1 m := by
      have : s ∘ g = id := funext hsg
      rw [this]; exact hasDerivAt_id m
    exact h1.unique h2
  refine ⟨L, g, hL, hgsm, fun σ => ⟨s σ, hgs σ⟩, fun m => ?_, fun m m' => ?_⟩
  · have hcd' : HasDerivAt c (deriv c (g m)) (g m) :=
      (hc.differentiable (by simp) (g m)).hasDerivAt
    have := hcd'.scomp m (hgd m)
    rw [this.deriv, norm_smul, Real.norm_eq_abs]
    have h1 := hg' m
    have hpos := hvpos (g m)
    have hdg : 0 < deriv g m := by
      by_contra hle; push Not at hle; nlinarith
    rw [abs_of_pos hdg]
    simp only [hv] at h1
    linarith
  · constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : g m = g m' + k * (2 * Real.pi) := by linarith
      have := congrArg s h1
      rw [hsg, hshiftZ, hsg] at this
      linarith
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 : s (g m' + i * (2 * Real.pi)) = s (g m) := by
        rw [hshiftZ, hsg, hsg]; linarith
      have := hmono.injective h1
      linarith

/-! ### The unimodular completion -/

theorem exists_unimodular {M N : ℤ} (hcop : Nat.Coprime M.natAbs N.natAbs) :
    ∃ j₁ j₂ : ℤ, j₁ * M - j₂ * N = 1 := by
  have h := Int.gcd_eq_gcd_ab M N
  have h1 : Int.gcd M N = 1 := hcop
  rw [h1] at h
  exact ⟨Int.gcdA M N, -Int.gcdB M N, by push_cast at h; linarith⟩

theorem sameAngle_zero_iff (x : ℝ) : SameAngle x 0 ↔ ∃ k : ℤ, x = k * (2 * Real.pi) := by
  simp [SameAngle]

/-- For `j₁ M - j₂ N = 1`, the lattice `2πℤ²` in the basis `(j, k)`, `k = (N, M)`. -/
theorem sameAngle_unimodular {j₁ j₂ M N : ℤ} (hd : j₁ * M - j₂ * N = 1) (A B : ℝ) :
    (SameAngle (A * j₁ + B * N) 0 ∧ SameAngle (A * j₂ + B * M) 0) ↔
      (SameAngle A 0 ∧ SameAngle B 0) := by
  have hd' : (j₁ : ℝ) * M - j₂ * N = 1 := by exact_mod_cast hd
  simp only [sameAngle_zero_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨M * a - N * b, ?_⟩, ⟨j₁ * b - j₂ * a, ?_⟩⟩
    · push_cast
      linear_combination -A * hd' + (M : ℝ) * ha - (N : ℝ) * hb
    · push_cast
      linear_combination -B * hd' + (j₁ : ℝ) * hb - (j₂ : ℝ) * ha
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a * j₁ + b * N, ?_⟩, ⟨a * j₂ + b * M, ?_⟩⟩
    · push_cast; rw [ha, hb]; ring
    · push_cast; rw [ha, hb]; ring

/-- **The meridian** of a torus `S = Y(ℝ²)` on which the rotations about the axis `(o, e)` are
the translations by `v (N, M)`, `(M, N)` coprime, and which avoids the axis: a smooth curve by
arclength in a half-plane through the axis, whose rotations cover `S` with fibers
`(L ℤ) × (2π ℤ)` (`γ₀ : ℝ/Lℤ → S₀ ∩ Π₀`). -/
theorem exists_meridian {o e : E3} (he : ‖e‖ = 1) {S : Set E3} {Y : ℝ × ℝ → E3}
    (hY : ContDiff ℝ ∞ Y) (hrange : Set.range Y = S)
    (hfib : ∀ u v : ℝ × ℝ, Y u = Y v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2)
    (himm : ∀ u : ℝ × ℝ, Function.Injective (fderiv ℝ Y u))
    {M N : ℤ} (hcop : Nat.Coprime M.natAbs N.natAbs)
    (hrot : ∀ u : ℝ × ℝ, ∀ v : ℝ, rotatePoint o e v (Y u) = Y (u + v • ((N : ℝ), (M : ℝ))))
    (haxis : ∀ x ∈ S, rotationField o e x ≠ 0) :
    ∃ (γ : ℝ → E3) (L : ℝ) (a : E3), IsMeridian o e S γ L a := by
  obtain ⟨j₁, j₂, hd⟩ := exists_unimodular hcop
  have hd' : (j₁ : ℝ) * M - j₂ * N = 1 := by exact_mod_cast hd
  -- the unimodular change of angles
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ → ℝ → ℝ × ℝ,
      Λ = fun σ v => (σ * (j₁ : ℝ) + v * (N : ℝ), σ * (j₂ : ℝ) + v * (M : ℝ)) := ⟨_, rfl⟩
  have hrotΛ : ∀ σ v w : ℝ, rotatePoint o e w (Y (Λ σ v)) = Y (Λ σ (v + w)) := by
    intro σ v w
    rw [hrot]
    congr 1
    rw [hΛ]
    ext <;> simp <;> ring
  have hfibΛ : ∀ σ v σ' v' : ℝ, Y (Λ σ v) = Y (Λ σ' v') ↔ SameAngle σ σ' ∧ SameAngle v v' := by
    intro σ v σ' v'
    rw [hfib, hΛ]
    have key := sameAngle_unimodular hd (σ - σ') (v - v')
    have e1 : ∀ x y : ℝ, SameAngle x y ↔ SameAngle (x - y) 0 := fun x y => by
      simp [SameAngle]
    simp only
    rw [e1 (σ * (j₁ : ℝ) + v * (N : ℝ)), e1 (σ * (j₂ : ℝ) + v * (M : ℝ)), e1 σ, e1 v]
    have h1 : σ * (j₁ : ℝ) + v * (N : ℝ) - (σ' * (j₁ : ℝ) + v' * (N : ℝ)) =
        (σ - σ') * j₁ + (v - v') * N := by ring
    have h2 : σ * (j₂ : ℝ) + v * (M : ℝ) - (σ' * (j₂ : ℝ) + v' * (M : ℝ)) =
        (σ - σ') * j₂ + (v - v') * M := by ring
    rw [h1, h2]
    exact key
  have hΛs : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → ContDiff ℝ ∞ fun σ => Λ σ (θ σ) := by
    intro θ hθ
    rw [hΛ]
    exact ((contDiff_id.mul contDiff_const).add (hθ.mul contDiff_const)).prodMk
      ((contDiff_id.mul contDiff_const).add (hθ.mul contDiff_const))
  have hmemS : ∀ u, Y u ∈ S := fun u => hrange ▸ mem_range_self u
  -- the curve `c₀ σ = Y(σ j)` and its azimuth lift
  have hc₀ : ContDiff ℝ ∞ fun σ => Y (Λ σ 0) := hY.comp (hΛs contDiff_const)
  obtain ⟨a, θ, ha, hae, hθs, hplane⟩ :=
    exists_azimuth he hc₀ fun σ => haxis _ (hmemS _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ → E3, c = fun σ => Y (Λ σ (θ σ)) := ⟨_, rfl⟩
  have hcT : ∀ σ, rotatePoint o e (θ σ) (Y (Λ σ 0)) = c σ := fun σ => by
    rw [hrotΛ, zero_add, hc]
  have hcs : ContDiff ℝ ∞ c := by rw [hc]; exact hY.comp (hΛs hθs)
  -- `c` is regular
  have hc' : ∀ σ, deriv c σ ≠ 0 := by
    intro σ
    have hθd : HasDerivAt θ (deriv θ σ) σ := (hθs.differentiable (by simp) σ).hasDerivAt
    have hl : HasDerivAt (fun σ => Λ σ (θ σ))
        ((j₁ : ℝ) + deriv θ σ * N, (j₂ : ℝ) + deriv θ σ * M) σ := by
      rw [hΛ]
      refine HasDerivAt.prodMk ?_ ?_
      · have := ((hasDerivAt_id' σ).mul_const (j₁ : ℝ)).add (hθd.mul_const (N : ℝ))
        rw [one_mul] at this
        exact this
      · have := ((hasDerivAt_id' σ).mul_const (j₂ : ℝ)).add (hθd.mul_const (M : ℝ))
        rw [one_mul] at this
        exact this
    have hYd : HasFDerivAt Y (fderiv ℝ Y (Λ σ (θ σ))) (Λ σ (θ σ)) :=
      (hY.differentiable (by simp) _).hasFDerivAt
    have hcd := hYd.comp_hasDerivAt σ hl
    have hcd' : HasDerivAt c (fderiv ℝ Y (Λ σ (θ σ))
        ((j₁ : ℝ) + deriv θ σ * N, (j₂ : ℝ) + deriv θ σ * M)) σ := by
      rw [hc]; exact hcd
    rw [hcd'.deriv]
    intro h0
    have hz := himm _ (h0.trans (map_zero _).symm)
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have : (j₁ : ℝ) * M - j₂ * N = 0 := by
      have e1 : (j₁ : ℝ) = -(deriv θ σ * N) := by linarith
      have e2 : (j₂ : ℝ) = -(deriv θ σ * M) := by linarith
      rw [e1, e2]; ring
    linarith
  -- `c` is `2π`-periodic: the two points of the half-plane on one orbit agree
  have hcper : Function.Periodic c (2 * Real.pi) := by
    intro σ
    have hshift : Y (Λ (σ + 2 * Real.pi) (θ (σ + 2 * Real.pi))) =
        Y (Λ σ (θ (σ + 2 * Real.pi))) :=
      (hfibΛ _ _ _ _).2 ⟨⟨1, by push_cast; ring⟩, ⟨0, by simp⟩⟩
    have hrel : c (σ + 2 * Real.pi) =
        rotatePoint o e (θ (σ + 2 * Real.pi) - θ σ) (c σ) := by
      rw [hc]
      simp only
      rw [hshift, hrotΛ]
      congr 2
      ring
    obtain ⟨r, z, hr, hrz⟩ := hplane σ
    obtain ⟨r', z', hr', hrz'⟩ := hplane (σ + 2 * Real.pi)
    rw [hcT] at hrz hrz'
    rw [hrel] at hrz' ⊢
    exact rotatePoint_eq_of_halfPlane he ha hae hr hrz hr' hrz'
  have hcSame : ∀ σ σ', SameAngle σ σ' → c σ = c σ' := by
    rintro σ σ' ⟨k, hk⟩
    rw [show σ = σ' + k * (2 * Real.pi) by linarith]
    exact (hcper.int_mul k) σ'
  -- arclength
  obtain ⟨L, g, hL, hgs, hgsurj, hspeed, hgfib⟩ := exists_arclength hcs hc' hcper
  refine ⟨c ∘ g, L, a, ⟨hL, ha, hae, hcs.comp hgs, hspeed, fun m => ?_, fun m => ?_,
    fun x hx => ?_, fun m m' φ φ' => ?_⟩⟩
  · -- plane
    obtain ⟨r, z, hr, hrz⟩ := hplane (g m)
    exact ⟨r, z, hr, by rw [Function.comp_apply, ← hcT]; exact hrz⟩
  · -- mem
    rw [Function.comp_apply, hc]; exact hmemS _
  · -- cover
    rw [← hrange] at hx
    obtain ⟨u, rfl⟩ := hx
    set σ : ℝ := (M : ℝ) * u.1 - (N : ℝ) * u.2 with hσ
    set v : ℝ := -((j₂ : ℝ) * u.1) + (j₁ : ℝ) * u.2 with hv
    have hu : Λ σ v = u := by
      rw [hΛ]
      ext
      · simp only [hσ, hv]; linear_combination u.1 * hd'
      · simp only [hσ, hv]; linear_combination u.2 * hd'
    obtain ⟨m, hm⟩ := hgsurj σ
    refine ⟨m, v - θ σ, ?_⟩
    rw [Function.comp_apply, hm, hc]
    simp only
    rw [hrotΛ, add_sub_cancel, hu]
  · -- fibers
    simp only [Function.comp_apply]
    set σ := g m
    set σ' := g m'
    have e1 : rotatePoint o e φ (c σ) = Y (Λ σ (θ σ + φ)) := by rw [hc]; exact hrotΛ _ _ _
    have e2 : rotatePoint o e φ' (c σ') = Y (Λ σ' (θ σ' + φ')) := by rw [hc]; exact hrotΛ _ _ _
    constructor
    · intro h
      rw [e1, e2, hfibΛ] at h
      obtain ⟨hσσ, ⟨k₁, hk₁⟩⟩ := h
      refine ⟨(hgfib m m').1 hσσ, ?_⟩
      have hcc := hcSame _ _ hσσ
      rw [hc] at hcc
      obtain ⟨-, ⟨k₂, hk₂⟩⟩ := (hfibΛ _ _ _ _).1 hcc
      exact ⟨k₁ - k₂, by push_cast; linarith⟩
    · rintro ⟨hi, hk⟩
      rw [hcSame _ _ ((hgfib m m').2 hi)]
      exact rotatePoint_sameAngle o e hk _

end QS.FlatFrontierChart

end
