module

public import QS.Defs.CoreAction
public import QS.Defs.RotationMatch
import QS.Proofs.PropagateFlow
import QS.Lib.FrenetCross
import Mathlib.Analysis.ODE.ExistUnique

/-! The axis in `AngularRigidity` (`statements/AngularRigidity.md`). On an invariant set where
the generator is the rotation field, ODE uniqueness identifies the flow with
rotation. The core orbit is then preserved by every rotation. -/

public section

namespace QS

namespace AngularAssembly

open Set

/-- The rotation about `e` commutes with the cross product by `e`, for any `e`. -/
theorem rotateVector_cross (e y : E3) (v : ℝ) :
    rotateVector e v (cross e y) = cross e (rotateVector e v y) := by
  simp only [rotateVector, cross_add_right', cross_smul_right', cross_self_eq_zero,
    inner_cross_self_left, mul_zero, zero_smul, smul_zero, add_zero]

/-- The rotation is linear. -/
theorem rotateVector_smul (e y : E3) (v c : ℝ) :
    rotateVector e v (c • y) = c • rotateVector e v y := by
  rw [← rotateCLM_apply, ← rotateCLM_apply, map_smul]

/-- On an invariant set where the generator is the unit rotation field, the flow is the
rotation. No openness is needed: both curves solve the same Lipschitz equation. -/
theorem flow_eq_rotatePoint_on {S : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {o e : E3}
    (he : ‖e‖ = 1) (vel : ∀ x ∈ S, ∀ v : ℝ, HasDerivAt (fun w => Φ w x) (K (Φ v x)) v)
    (zero : ∀ x ∈ S, Φ 0 x = x) (mem : ∀ x ∈ S, ∀ v : ℝ, Φ v x ∈ S)
    (hK : Set.EqOn K (rotationField o e) S) :
    ∀ x ∈ S, ∀ v, Φ v x = rotatePoint o e v x := by
  intro x hx
  have := ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
    (K := ‖crossLeftCLM e‖₊) (t₀ := 0) (f := fun w => Φ w x) (g := fun w => rotatePoint o e w x)
    (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
    (fun t => ⟨by rw [← hK (mem x hx t)]; exact vel x hx t, trivial⟩)
    (fun t => ⟨hasDerivAt_rotatePoint he x t, trivial⟩)
    (by simp only [zero x hx, rotatePoint_zero])
  exact fun v => congrFun this v

/-- If the action on the core orbit is the rotation, every rotation preserves the core. -/
theorem image_axis {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) (sub : Γ ⊆ U) {o e : E3}
    (flow : ∀ x ∈ Γ, ∀ v, Φ v x = rotatePoint o e v x) (v : ℝ) :
    rotatePoint o e v '' Γ = Γ := by
  have mem : ∀ x ∈ Γ, ∀ w, Φ w x ∈ Γ := fun x hx w => core.orbit x hx ▸ ⟨w, rfl⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [← flow x hx v]
    exact mem x hx v
  · intro y hy
    refine ⟨Φ (-v) y, mem y hy (-v), ?_⟩
    rw [← flow _ (mem y hy (-v)) v, ← core.extended.action.add y (sub hy),
      add_neg_cancel, core.extended.action.zero y (sub hy)]

end AngularAssembly

end QS
