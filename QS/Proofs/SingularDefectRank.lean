module

public import QS.Defs.NormalJets
public import QS.Defs.AngularAction
public import QS.Defs.Filling
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! First part of `SingularDefectBounds`. On the punctured solid `∇Ψ = a(s) ∇s`, so at a zero of
the speed `a(s)` the primitive is critical and its Hessian is `∇s ⊗ d(a ∘ s)`, of rank at most
one. -/

public section

namespace QS.SingularDefect

open Set Filter Topology
open scoped ContDiff

/-- An operator `v ↦ ℓ v • g` has rank at most one. -/
theorem finrank_range_smulRight_le (ℓ : E3 →L[ℝ] ℝ) (g : E3) :
    Module.finrank ℝ (LinearMap.range (ℓ.smulRight g).toLinearMap) ≤ 1 := by
  have hle : LinearMap.range (ℓ.smulRight g).toLinearMap ≤ ℝ ∙ g := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨ℓ v, by simp⟩
  calc Module.finrank ℝ (LinearMap.range (ℓ.smulRight g).toLinearMap)
      ≤ Module.finrank ℝ (ℝ ∙ g) := Submodule.finrank_mono hle
    _ ≤ 1 := by
      by_cases hg : g = 0
      · rw [hg, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
      · rw [finrank_span_singleton hg]

/-- At a zero of the speed off the core the primitive is critical with rank at most one. -/
theorem zero_speed_critical {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (hL : IsRegularLabel (U \ Γ) B p s I)
    (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) :
    ∀ x ∈ U \ Γ, a (s x) = 0 → fderiv ℝ Ψ x = 0 ∧ primitiveRank Ψ x ≤ 1 := by
  intro x hx ha
  have hV : IsOpen (U \ Γ) := hL.isOpen
  have hgrad : ∀ y ∈ U \ Γ, gradient Ψ y = a (s y) • gradient s y := hR.speed
  refine ⟨?_, ?_⟩
  · ext1 w
    rw [fderiv_eq_inner_gradient, hgrad x hx, ha, zero_smul, inner_zero_left]
    rfl
  · have hsx : s x ∈ I := hL.image_eq ▸ mem_image_of_mem s hx
    have hsd : DifferentiableAt ℝ s x :=
      (hL.smooth.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
    have had : DifferentiableAt ℝ a (s x) :=
      (hR.speed_smooth.contDiffAt (hL.interval_open.mem_nhds hsx)).differentiableAt (by simp)
    have hcd : DifferentiableAt ℝ (fun y => a (s y)) x := had.comp x hsd
    have hgd : DifferentiableAt ℝ (gradient s) x :=
      ((contDiffOn_gradient hL.smooth hV).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
    have hev : gradient Ψ =ᶠ[𝓝 x] fun y => a (s y) • gradient s y :=
      Filter.eventually_of_mem (hV.mem_nhds hx) hgrad
    have hH : primitiveHessian Ψ x =
        (fderiv ℝ (fun y => a (s y)) x).smulRight (gradient s x) := by
      unfold primitiveHessian
      rw [hev.fderiv_eq, fderiv_fun_smul hcd hgd]
      simp only [ha, zero_smul, zero_add]
    unfold primitiveRank
    rw [hH]
    exact finrank_range_smulRight_le _ _

end QS.SingularDefect
