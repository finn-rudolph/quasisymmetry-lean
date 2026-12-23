module

public import QS.Proofs.ResonantJetFrame
public import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import QS.Lib.FrenetCross
import Mathlib.Tactic.Module

/-! Differentiation in the unnormalized frame. All identities to be differentiated
are only assumed on the open set `W`. -/

public section

namespace QS.ResonantBand.JetFrame

open InnerProductSpace Filter Topology VectorField
open scoped ContDiff

variable {W : Set E3} {T K V : E3 → E3} {w x τ l : E3 → ℝ}
  (j : JetFrame W T K V w x τ l) {z : E3}

include j

theorem dt (hz : z ∈ W) : DifferentiableAt ℝ T z :=
  (j.tSmooth.contDiffAt (j.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem dk (hz : z ∈ W) : DifferentiableAt ℝ K z :=
  (j.kSmooth.contDiffAt (j.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem dv (hz : z ∈ W) : DifferentiableAt ℝ V z :=
  (j.vSmooth.contDiffAt (j.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem diff {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g W) (hz : z ∈ W) :
    DifferentiableAt ℝ g z :=
  (hg.contDiffAt (j.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem primeSmooth {g : E3 → ℝ} (hg : ContDiffOn ℝ ∞ g W) :
    ContDiffOn ℝ ∞ (D T g) W :=
  (hg.fderiv_of_isOpen j.isOpen (by simp)).clm_apply j.tSmooth

theorem tv_zero (hz : z ∈ W) : lieBracket ℝ T V z = 0 := by
  rw [lieBracket, j.tV z hz, j.vT z hz, sub_self]

theorem vt_zero (hz : z ∈ W) : lieBracket ℝ V T z = 0 := by
  rw [lieBracket_swap, j.tv_zero hz, neg_zero]

/-- Commuting the binormal and tangent derivatives on an arbitrary smooth field. -/
theorem commute (hz : z ∈ W) {F : E3 → E3} (hF : ContDiffOn ℝ ∞ F W) :
    fderiv ℝ (fun u => fderiv ℝ F u (T u)) z (V z) =
      fderiv ℝ (fun u => fderiv ℝ F u (V u)) z (T z) := by
  have e := fderiv_apply_lieBracket (hF.contDiffAt (j.isOpen.mem_nhds hz))
    (by simp) (j.dv hz) (j.dt hz)
  rw [j.vt_zero hz, map_zero] at e
  exact sub_eq_zero.mp e.symm

/-- Differentiate a sum of two transverse terms, even if the expansion is local. -/
theorem diff₂ (hz : z ∈ W) (U : E3 → E3) {F : E3 → E3} {a b : E3 → ℝ}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (he : ∀ u ∈ W, F u = a u • K u + b u • V u) :
    fderiv ℝ F z (U z) =
      a z • fderiv ℝ K z (U z) + D U a z • K z +
      (b z • fderiv ℝ V z (U z) + D U b z • V z) := by
  have e : F =ᶠ[𝓝 z] fun u => a u • K u + b u • V u :=
    eventually_of_mem (j.isOpen.mem_nhds hz) he
  rw [e.fderiv_eq, fderiv_fun_add (ha.fun_smul (j.dk hz)) (hb.fun_smul (j.dv hz)),
    fderiv_fun_smul ha (j.dk hz), fderiv_fun_smul hb (j.dv hz)]
  rfl

theorem diff₃ (hz : z ∈ W) (U : E3 → E3) {F : E3 → E3} {a b c : E3 → ℝ}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hc : DifferentiableAt ℝ c z)
    (he : ∀ u ∈ W, F u = a u • T u + b u • K u + c u • V u) :
    fderiv ℝ F z (U z) =
      a z • fderiv ℝ T z (U z) + D U a z • T z +
      (b z • fderiv ℝ K z (U z) + D U b z • K z) +
      (c z • fderiv ℝ V z (U z) + D U c z • V z) := by
  have e : F =ᶠ[𝓝 z] fun u => a u • T u + b u • K u + c u • V u :=
    eventually_of_mem (j.isOpen.mem_nhds hz) he
  have d₁ := ha.fun_smul (j.dt hz)
  have d₂ := hb.fun_smul (j.dk hz)
  rw [e.fderiv_eq, fderiv_fun_add (d₁.fun_add d₂) (hc.fun_smul (j.dv hz)),
    fderiv_fun_add d₁ d₂, fderiv_fun_smul ha (j.dt hz), fderiv_fun_smul hb (j.dk hz),
    fderiv_fun_smul hc (j.dv hz)]
  rfl

/-- Bracket with a field expanded in the frame. -/
theorem bracket₃ (hz : z ∈ W) (U : E3 → E3) {F : E3 → E3} {a b c : E3 → ℝ}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hc : DifferentiableAt ℝ c z)
    (he : ∀ u ∈ W, F u = a u • T u + b u • K u + c u • V u) :
    lieBracket ℝ U F z =
      a z • lieBracket ℝ U T z + D U a z • T z +
      (b z • lieBracket ℝ U K z + D U b z • K z) +
      (c z • lieBracket ℝ U V z + D U c z • V z) := by
  rw [lieBracket, j.diff₃ hz U ha hb hc he, he z hz, map_add, map_add,
    map_smul, map_smul, map_smul, lieBracket, lieBracket, lieBracket]
  module

theorem t_dot_v (z : E3) : inner ℝ (T z) (V z) = 0 := by
  rw [j.vEq, real_inner_comm, inner_cross_self_left]

theorem k_dot_v (z : E3) : inner ℝ (K z) (V z) = 0 := by
  rw [j.vEq, real_inner_comm, inner_cross_self_right]

theorem v_dot_v (hz : z ∈ W) : inner ℝ (V z) (V z) = w z := by
  rw [j.vEq, real_inner_self_eq_norm_sq, norm_cross_sq_eq, j.unit z hz, j.orth z hz, j.wEq]
  ring

theorem k_dot_k (z : E3) : inner ℝ (K z) (K z) = w z := by
  rw [j.wEq, real_inner_self_eq_norm_sq]

end QS.ResonantBand.JetFrame
