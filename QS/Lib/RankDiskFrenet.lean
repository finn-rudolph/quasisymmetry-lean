module

public import QS.Defs.Frenet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Periodicity and smoothness of the Frenet data of a smooth periodic curve with positive
curvature. -/

@[expose] public section

namespace QS.RankDisk

open QS
open scoped ContDiff

theorem periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {c : ℝ}
    (hf : Function.Periodic f c) : Function.Periodic (deriv f) c := fun x => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun g => deriv g x) (funext hf)

section periodic

variable {γ : ℝ → E3} {c : ℝ} (hγ : Function.Periodic γ c)
include hγ

theorem curvature_periodic : Function.Periodic (Frenet.curvature γ) c := fun x => by
  simp only [Frenet.curvature, periodic_deriv (periodic_deriv hγ) x]

theorem normal_periodic : Function.Periodic (Frenet.normal γ) c := fun x => by
  simp only [Frenet.normal, curvature_periodic hγ x, periodic_deriv (periodic_deriv hγ) x]

theorem binormal_periodic : Function.Periodic (Frenet.binormal γ) c := fun x => by
  simp only [Frenet.binormal, normal_periodic hγ x, periodic_deriv hγ x]

theorem torsion_periodic : Function.Periodic (Frenet.torsion γ) c := fun x => by
  simp only [Frenet.torsion, binormal_periodic hγ x, periodic_deriv (normal_periodic hγ) x]

end periodic

section smooth

variable {γ : ℝ → E3} (hγ : ContDiff ℝ ∞ γ) (hk : ∀ l, 0 < Frenet.curvature γ l)
include hγ hk

theorem curvature_contDiff : ContDiff ℝ ∞ (Frenet.curvature γ) := by
  have h2 : ContDiff ℝ ∞ (deriv (deriv γ)) := hγ.iterate_deriv 2
  refine h2.norm ℝ fun l h0 => ?_
  have := hk l
  simp only [Frenet.curvature, h0, norm_zero, lt_self_iff_false] at this

theorem normal_contDiff : ContDiff ℝ ∞ (Frenet.normal γ) := by
  have h2 : ContDiff ℝ ∞ (deriv (deriv γ)) := hγ.iterate_deriv 2
  have hi : ContDiff ℝ ∞ fun l => (Frenet.curvature γ l)⁻¹ :=
    (curvature_contDiff hγ hk).inv fun l => (hk l).ne'
  exact hi.smul h2

theorem binormal_contDiff : ContDiff ℝ ∞ (Frenet.binormal γ) := by
  have h1 : ContDiff ℝ ∞ (deriv γ) := hγ.iterate_deriv 1
  rw [← contDiffOn_univ]
  exact contDiffOn_cross h1.contDiffOn (normal_contDiff hγ hk).contDiffOn

theorem torsion_contDiff : ContDiff ℝ ∞ (Frenet.torsion γ) := by
  have h1 : ContDiff ℝ ∞ (deriv (Frenet.normal γ)) := (normal_contDiff hγ hk).iterate_deriv 1
  exact h1.inner ℝ (binormal_contDiff hγ hk)

end smooth

end QS.RankDisk
