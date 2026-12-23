module

public import QS.Defs.AngularAction
public import QS.Defs.Rotation
public import QS.Defs.RotationMatch
public import QS.Proofs.PropagateFlat
import QS.Lib.FrenetCross
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-! The flow of a rotation field for `PropagateRotation` (`statements/PropagateRotation.md`).
A free circle action whose generator equals `e × (x - o)` on its open domain is the
Rodrigues rotation there, by uniqueness of solutions of the linear ODE. The field and
label invariance of the action then give the rotation symmetry of `B` and of each leaf. -/

public section

namespace QS

open Filter Topology Set
open scoped ContDiff

/-- The Rodrigues rotation as a continuous linear map. -/
noncomputable def rotateCLM (e : E3) (v : ℝ) : E3 →L[ℝ] E3 :=
  Real.cos v • ContinuousLinearMap.id ℝ E3 + Real.sin v • crossLeftCLM e +
    (1 - Real.cos v) • (innerSL ℝ e).smulRight e

theorem rotateCLM_apply (e : E3) (v : ℝ) (y : E3) : rotateCLM e v y = rotateVector e v y := by
  simp only [rotateCLM, rotateVector, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, crossLeftCLM_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, real_inner_comm e y]

theorem rotatePoint_eq_rotateCLM (o e : E3) (v : ℝ) (x : E3) :
    rotatePoint o e v x = o + rotateCLM e v (x - o) := by
  rw [rotateCLM_apply, rotatePoint]

theorem hasFDerivAt_rotatePoint (o e : E3) (v : ℝ) (x : E3) :
    HasFDerivAt (rotatePoint o e v) (rotateCLM e v) x := by
  have h : rotatePoint o e v = fun x => o + rotateCLM e v (x - o) :=
    funext (rotatePoint_eq_rotateCLM o e v)
  rw [h]
  have := ((rotateCLM e v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).const_add o
  simpa using this

theorem fderiv_rotatePoint_apply (o e : E3) (v : ℝ) (x y : E3) :
    fderiv ℝ (rotatePoint o e v) x y = rotateVector e v y := by
  rw [(hasFDerivAt_rotatePoint o e v x).fderiv, rotateCLM_apply]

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

/-- The rotation field is Lipschitz. -/
theorem lipschitzWith_rotationField (o e : E3) :
    LipschitzWith ‖crossLeftCLM e‖₊ (rotationField o e) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [dist_eq_norm, dist_eq_norm, rotationField_eq_crossLeftCLM, rotationField_eq_crossLeftCLM,
    ← map_sub, sub_sub_sub_cancel_right, coe_nnNorm]
  exact (crossLeftCLM e).le_opNorm _

/-- A free circle action whose generator is the unit rotation field on its domain is the rotation. -/
theorem flow_eq_rotatePoint {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {o e : E3}
    (act : IsFreeCircleAction V Φ K) (he : ‖e‖ = 1) (hK : Set.EqOn K (rotationField o e) V) :
    ∀ x ∈ V, ∀ v, Φ v x = rotatePoint o e v x := by
  intro x hx
  have hmem : ∀ v, Φ v x ∈ V := fun v => act.image_eq v ▸ Set.mem_image_of_mem (Φ v) hx
  have := ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
    (K := ‖crossLeftCLM e‖₊) (t₀ := 0) (f := fun w => Φ w x) (g := fun w => rotatePoint o e w x)
    (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
    (fun t => ⟨by rw [← hK (hmem t)]; exact act.velocity x hx t, trivial⟩)
    (fun t => ⟨hasDerivAt_rotatePoint he x t, trivial⟩)
    (by simp only [act.zero x hx, rotatePoint_zero])
  exact fun v => congrFun this v

/-- The rotations preserve the domain of the action. -/
theorem image_rotatePoint_eq {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {o e : E3}
    (act : IsFreeCircleAction V Φ K) (he : ‖e‖ = 1) (hK : Set.EqOn K (rotationField o e) V)
    (v : ℝ) : rotatePoint o e v '' V = V := by
  exact (Set.image_congr fun x hx => (flow_eq_rotatePoint act he hK x hx v).symm).trans
    (act.image_eq v)

/-- An invariant field rotates with the action. -/
theorem field_rotatePoint {V : Set E3} {Φ : ℝ → E3 → E3} {K B : E3 → E3} {o e : E3}
    (hV : IsOpen V) (act : IsFreeCircleAction V Φ K) (he : ‖e‖ = 1)
    (hK : Set.EqOn K (rotationField o e) V)
    (hB : ∀ x ∈ V, ∀ v : ℝ, fderiv ℝ (Φ v) x (B x) = B (Φ v x)) :
    ∀ x ∈ V, ∀ v : ℝ, B (rotatePoint o e v x) = rotateVector e v (B x) := by
  intro x hx v
  have hflow := flow_eq_rotatePoint act he hK
  have heq : Φ v =ᶠ[𝓝 x] rotatePoint o e v :=
    Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy => hflow y hy v
  rw [← hflow x hx v, ← hB x hx v, heq.fderiv_eq, fderiv_rotatePoint_apply]

/-- An invariant label: the rotations preserve every full level. -/
theorem leaf_rotatePoint {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {s : E3 → ℝ} {o e : E3}
    (act : IsFreeCircleAction V Φ K) (he : ‖e‖ = 1) (hK : Set.EqOn K (rotationField o e) V)
    (hs : ∀ x ∈ V, ∀ v : ℝ, s (Φ v x) = s x) (v t : ℝ) :
    rotatePoint o e v '' leaf V s t = leaf V s t := by
  have hflow := flow_eq_rotatePoint act he hK
  have hmem : ∀ x ∈ V, ∀ w, Φ w x ∈ V :=
    fun x hx w => act.image_eq w ▸ Set.mem_image_of_mem (Φ w) hx
  ext y
  constructor
  · rintro ⟨x, ⟨hxV, hxs⟩, rfl⟩
    rw [← hflow x hxV v]
    exact ⟨hmem x hxV v, (hs x hxV v).trans hxs⟩
  · rintro ⟨hyV, hys⟩
    refine ⟨Φ (-v) y, ⟨hmem y hyV (-v), (hs y hyV (-v)).trans hys⟩, ?_⟩
    rw [← hflow _ (hmem y hyV (-v)) v, ← act.add y hyV, add_neg_cancel, act.zero y hyV]

/-- On a regular band, agreement of the generator with one unit rotation on all of `V`
gives the rotation symmetry of the domain, the field and every leaf. -/
theorem isRotationSymmetry_of_eqOn {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} (hV : IsOpen V)
    (act : IsRegularAngularAction V B s I Φ K Ψ A a) (he : ‖e‖ = 1)
    (hK : Set.EqOn K (rotationField o e) V) : IsRotationSymmetry V ∅ B s I o e := by
  intro v
  refine ⟨image_rotatePoint_eq act.action he hK v,
    fun x hx => field_rotatePoint hV act.action he hK act.field_invariant x hx v, ?_⟩
  intro t _
  rw [Set.sdiff_empty]
  exact leaf_rotatePoint act.action he hK act.label_invariant v t

end QS
