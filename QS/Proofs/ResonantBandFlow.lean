module

public import QS.Defs.AngularAction
public import QS.Defs.Rotation
public import QS.Defs.RotationMatch
import QS.Lib.FrenetCross
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Group.Int.Units

/-! Flows of rotation fields inside a free circle action, for `ResonantAzimuthal`.
If the generator equals `e × (x - o)` on an invariant subset `W` of the domain, the action on `W`
is the rotation through angle `‖e‖ v` (uniqueness for the linear ODE). The exact stabilizer `2πℤ`
of the action then forces `‖e‖ = 1`, and the label invariance gives invariant leaves.
The flow argument follows `PropagateFlow.lean` with a scaled angle. -/

public section

namespace QS.ResonantBand

open Filter Topology Set

noncomputable section

/-- The cross product with a fixed vector, as a continuous linear map. -/
def crossCLM (e : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := cross e
      map_add' := cross_add_right' e
      map_smul' := fun c v => cross_smul_right' c e v }

theorem crossCLM_apply (e v : E3) : crossCLM e v = cross e v := by
  simp [crossCLM]

theorem rotationField_eq_crossCLM (o e x : E3) : rotationField o e x = crossCLM e (x - o) := by
  rw [crossCLM_apply, rotationField]

theorem hasFDerivAt_rotationField (o e x : E3) :
    HasFDerivAt (rotationField o e) (crossCLM e) x := by
  have h := (crossCLM e).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)
  convert h using 1
  · funext y
    simp [rotationField_eq_crossCLM]
  · ext v
    simp

/-- The rotation field is Lipschitz. -/
theorem lipschitzWith_rotationField (o e : E3) :
    LipschitzWith ‖crossCLM e‖₊ (rotationField o e) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [dist_eq_norm, dist_eq_norm, rotationField_eq_crossCLM, rotationField_eq_crossCLM,
    ← map_sub, sub_sub_sub_cancel_right, coe_nnNorm]
  exact (crossCLM e).le_opNorm _

theorem rotationField_smul (o e x : E3) (n : ℝ) :
    rotationField o (n • e) x = n • rotationField o e x := by
  simp only [rotationField, cross_smul_left']

theorem rotatePoint_zero (o e x : E3) : rotatePoint o e 0 x = x := by
  simp [rotatePoint, rotateVector]

/-- For unit `e`, the rotation is the flow of `rotationField o e`. -/
theorem hasDerivAt_rotatePoint {o e : E3} (he : ‖e‖ = 1) (x : E3) (v : ℝ) :
    HasDerivAt (fun w => rotatePoint o e w x) (rotationField o e (rotatePoint o e v x)) v := by
  set y := x - o with hy
  have h1 := (Real.hasDerivAt_cos v).smul_const y
  have h2 := (Real.hasDerivAt_sin v).smul_const (cross e y)
  have h3 := (((hasDerivAt_const v (1 : ℝ)).sub (Real.hasDerivAt_cos v)).mul_const
    (inner ℝ y e)).smul_const e
  have hd := ((h1.add h2).add h3).const_add o
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  refine hd.congr_deriv ?_
  simp only [rotationField, rotatePoint, rotateVector, add_sub_cancel_left, cross_add_right',
    cross_smul_right', cross_self_eq_zero, cross_cross_eq, hee, real_inner_comm e y, smul_zero,
    add_zero]
  module

/-- Rotation through the scaled angle `n v` about the unit `u` is the flow of `n u × (x - o)`. -/
theorem hasDerivAt_rotatePoint_mul {o u : E3} (hu : ‖u‖ = 1) (n : ℝ) (x : E3) (v : ℝ) :
    HasDerivAt (fun w => rotatePoint o u (n * w) x)
      (rotationField o (n • u) (rotatePoint o u (n * v) x)) v := by
  have h := (hasDerivAt_rotatePoint (o := o) hu x (n * v)).scomp v
    ((hasDerivAt_id v).const_mul n)
  rw [rotationField_smul]
  simpa [Function.comp_def] using h

/-- On an invariant subset where the generator is a rotation field, the action is the rotation. -/
theorem flow_eq_rotatePoint {V W : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {o e : E3}
    (act : IsFreeCircleAction V Φ K) (hWV : W ⊆ V) (hinv : ∀ x ∈ W, ∀ v, Φ v x ∈ W)
    (he : e ≠ 0) (hK : EqOn K (rotationField o e) W) :
    ∀ x ∈ W, ∀ v, Φ v x = rotatePoint o (‖e‖⁻¹ • e) (‖e‖ * v) x := by
  intro x hx
  have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  have hu : ‖‖e‖⁻¹ • e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hue : ‖e‖ • ‖e‖⁻¹ • e = e := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have := ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
    (K := ‖crossCLM e‖₊) (t₀ := 0) (f := fun w => Φ w x)
    (g := fun w => rotatePoint o (‖e‖⁻¹ • e) (‖e‖ * w) x)
    (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
    (fun t => ⟨by rw [← hK (hinv x hx t)]; exact act.velocity x (hWV hx) t, trivial⟩)
    (fun t => ⟨by simpa only [hue] using hasDerivAt_rotatePoint_mul hu ‖e‖ x t, trivial⟩)
    (by simp only [act.zero x (hWV hx), mul_zero, rotatePoint_zero])
  exact fun v => congrFun this v

/-- A full turn of a rotation is the identity. -/
theorem rotatePoint_two_pi (o e x : E3) : rotatePoint o e (2 * Real.pi) x = x := by
  simp [rotatePoint, rotateVector]

/-- Off the axis, a rotation through `θ` fixes the point only if `cos θ = 1`. -/
theorem cos_eq_one_of_rotatePoint_eq {o u x : E3} (hu : ‖u‖ = 1)
    (hx : rotationField o u x ≠ 0) {θ : ℝ} (h : rotatePoint o u θ x = x) : Real.cos θ = 1 := by
  set y := x - o with hy
  have hfix : rotateVector u θ y = y := by
    have := congrArg (fun z => z - o) h
    simpa [rotatePoint, ← hy] using this
  have hin := congrArg (fun z => inner ℝ z y) hfix
  simp only [rotateVector, inner_add_left, inner_smul_left, inner_cross_self_right,
    RCLike.conj_to_real, mul_zero, add_zero] at hin
  have hlag : ‖cross u y‖ ^ 2 = inner ℝ y y - inner ℝ u y ^ 2 := by
    rw [norm_cross_sq_eq, hu, real_inner_self_eq_norm_sq]
    ring
  rw [real_inner_comm u y] at hin
  have hR : ‖cross u y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have key : (Real.cos θ - 1) * ‖cross u y‖ ^ 2 = 0 := by
    rw [hlag]
    linear_combination hin
  rcases mul_eq_zero.mp key with h1 | h1
  · linarith
  · exact absurd h1 hR

/-- The exact stabilizer `2πℤ` forces unit angular speed. -/
theorem norm_eq_one_of_free {V W : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {o e : E3}
    (act : IsFreeCircleAction V Φ K) (hWV : W ⊆ V) (hinv : ∀ x ∈ W, ∀ v, Φ v x ∈ W)
    (hK : EqOn K (rotationField o e) W) {x : E3} (hx : x ∈ W) : ‖e‖ = 1 := by
  have hKx : K x ≠ 0 := act.nonzero x (hWV hx)
  have he : e ≠ 0 := by
    rintro rfl
    apply hKx
    rw [hK hx]
    simp [rotationField, cross]
  set n := ‖e‖ with hn_def
  have hn : 0 < n := norm_pos_iff.mpr he
  set u := n⁻¹ • e with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hue : rotationField o e x = n • rotationField o u x := by
    rw [← rotationField_smul, hu_def, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hRu : rotationField o u x ≠ 0 := by
    intro h0
    apply hKx
    rw [hK hx, hue, h0, smul_zero]
  have hflow := flow_eq_rotatePoint act hWV hinv he hK x hx
  -- a full period of the action gives `n ∈ ℤ`
  have h2pi : Φ (2 * Real.pi) x = x :=
    (act.free x (hWV hx) _).mpr ⟨1, by simp⟩
  rw [hflow] at h2pi
  obtain ⟨k₁, hk₁⟩ := (Real.cos_eq_one_iff _).mp
    (cos_eq_one_of_rotatePoint_eq hu hRu (by simpa [mul_comm] using h2pi))
  -- the time `2π / n` is a full turn of the rotation, hence a period of the action
  have hturn : Φ (2 * Real.pi / n) x = x := by
    rw [hflow, mul_div_cancel₀ _ hn.ne']
    exact rotatePoint_two_pi o _ x
  obtain ⟨k₂, hk₂⟩ := (act.free x (hWV hx) _).mp hturn
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hn₁ : n = k₁ := by
    have := hk₁
    field_simp at this
    linarith
  have hn₂ : n⁻¹ = k₂ := by
    rw [sub_zero, div_eq_iff hn.ne'] at hk₂
    have h' : (2 * Real.pi) * ((k₂ : ℝ) * n - 1) = 0 := by linear_combination -hk₂
    have h1 : (k₂ : ℝ) * n = 1 := by
      rcases mul_eq_zero.mp h' with h | h
      · exact absurd h hpi
      · linarith
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have hprod : k₁ * k₂ = 1 := by
    have : ((k₁ * k₂ : ℤ) : ℝ) = 1 := by
      push_cast
      rw [← hn₁, ← hn₂, mul_inv_cancel₀ hn.ne']
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod with h | h
  · rw [hn₁, h]; simp
  · have : n = -1 := by rw [hn₁, h]; simp
    linarith

/-- With unit `e`, the rotations preserve every leaf on which the generator is the rotation field. -/
theorem image_leaf_eq {V : Set E3} {s : E3 → ℝ} {D : Set ℝ} {Φ : ℝ → E3 → E3} {K : E3 → E3}
    {o e : E3} (act : IsFreeCircleAction V Φ K) (hs : ∀ x ∈ V, ∀ v, s (Φ v x) = s x)
    (he : ‖e‖ = 1) (hK : ∀ x ∈ V, s x ∈ D → K x = rotationField o e x) {t : ℝ} (ht : t ∈ D)
    (v : ℝ) : rotatePoint o e v '' leaf V s t = leaf V s t := by
  set W := {x | x ∈ V ∧ s x ∈ D} with hW
  have hmem : ∀ x ∈ V, ∀ w, Φ w x ∈ V :=
    fun x hx w => act.image_eq w ▸ Set.mem_image_of_mem (Φ w) hx
  have hinv : ∀ x ∈ W, ∀ w, Φ w x ∈ W :=
    fun x hx w => ⟨hmem x hx.1 w, show s (Φ w x) ∈ D by rw [hs x hx.1 w]; exact hx.2⟩
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hflow : ∀ x ∈ W, ∀ w, Φ w x = rotatePoint o e w x := by
    intro x hx w
    rw [flow_eq_rotatePoint (W := W) act (fun y hy => hy.1) hinv he0 (fun y hy => hK y hy.1 hy.2) x hx w,
      he, inv_one, one_smul, one_mul]
  ext y
  constructor
  · rintro ⟨x, ⟨hxV, hxs⟩, rfl⟩
    rw [← hflow x ⟨hxV, by rw [hxs]; exact ht⟩ v]
    exact ⟨hmem x hxV v, (hs x hxV v).trans hxs⟩
  · rintro ⟨hyV, hys⟩
    have hy' : Φ (-v) y ∈ W := hinv y ⟨hyV, by rw [hys]; exact ht⟩ (-v)
    refine ⟨Φ (-v) y, ⟨hy'.1, (hs y hyV (-v)).trans hys⟩, ?_⟩
    rw [← hflow _ hy' v, ← act.add y hyV, add_neg_cancel, act.zero y hyV]

end

end QS.ResonantBand
