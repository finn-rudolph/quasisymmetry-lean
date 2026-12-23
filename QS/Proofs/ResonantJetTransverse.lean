module

public import QS.Proofs.ResonantJetCalculus
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! The remaining frame derivatives in `ResonantAzimuthal`. Commuting on `T` first
gives the Hessian columns `∇_V K` and `∇_K K` without differentiating any
normalization. -/

public section

namespace QS.ResonantBand.JetFrame

open InnerProductSpace Filter Topology VectorField
open scoped ContDiff

noncomputable section

abbrev coefB (T : E3 → E3) (x τ : E3 → ℝ) (z : E3) : ℝ :=
  -D T τ z - 2 * x z * τ z

abbrev coefQ (T : E3 → E3) (x τ : E3 → ℝ) (z : E3) : ℝ :=
  D T x z + x z ^ 2 - τ z ^ 2

abbrev coefH (T : E3 → E3) (w x τ l : E3 → ℝ) (z : E3) : ℝ :=
  w z - D T x z + x z ^ 2 + 3 * τ z ^ 2 - 2 * l z * τ z

variable {W : Set E3} {T K V : E3 → E3} {w x τ l : E3 → ℝ}
  (j : JetFrame W T K V w x τ l) {z : E3}

include j

theorem tk_bracket (z : E3) (hz : z ∈ W) :
    lieBracket ℝ T K z =
      (-w z) • T z + (2 * x z) • K z + (2 * τ z - l z) • V z := by
  rw [lieBracket, j.tK z hz, j.kT z hz]
  module

private theorem along_eq (hz : z ∈ W) :
    (fun u => fderiv ℝ T u (T u)) =ᶠ[𝓝 z] K :=
  eventually_of_mem (j.isOpen.mem_nhds hz) j.tT

/-- `∇_V K = ∇_T ∇_V T` because `[V,T] = 0`. -/
theorem vK (z : E3) (hz : z ∈ W) : fderiv ℝ K z (V z) =
    (w z * τ z) • T z + coefB T x τ z • K z + coefQ T x τ z • V z := by
  have e := j.commute hz j.tSmooth
  have e' := j.diff₂ hz T (F := fun u => fderiv ℝ T u (V u))
    (j.diff j.τSmooth hz).fun_neg (j.diff j.xSmooth hz) j.vT
  rw [(j.along_eq hz).fderiv_eq, e', j.tK z hz, j.tV z hz] at e
  rw [e]
  simp only [coefB, coefQ, D, fderiv_fun_neg, neg_apply]
  module

/-- The extra `Tλ` in the binormal coefficient is kept here for the
Hessian symmetry check. -/
theorem kK (z : E3) (hz : z ∈ W) : fderiv ℝ K z (K z) =
    (w z * x z) • T z + coefH T w x τ l z • K z + (coefB T x τ z + D T l z) • V z := by
  have e := fderiv_apply_lieBracket (j.tSmooth.contDiffAt (j.isOpen.mem_nhds hz))
    (by simp) (j.dk hz) (j.dt hz)
  have e' := j.diff₂ hz T (F := fun u => fderiv ℝ T u (K u))
    (j.diff j.xSmooth hz).fun_neg ((j.diff j.lSmooth hz).fun_sub (j.diff j.τSmooth hz)) j.kT
  rw [(j.along_eq hz).fderiv_eq, e', lieBracket_swap, j.tk_bracket z hz, map_neg,
    map_add, map_add, map_smul, map_smul, map_smul, j.tT z hz, j.kT z hz,
    j.vT z hz, j.tK z hz, j.tV z hz] at e
  rw [eq_add_of_sub_eq e.symm]
  simp only [coefB, coefH, D, fderiv_fun_neg, neg_apply,
    fderiv_fun_sub (j.diff j.lSmooth hz) (j.diff j.τSmooth hz), sub_apply]
  module

private theorem cross_deriv (hz : z ∈ W) (u : E3) :
    fderiv ℝ V z u = cross (T z) (fderiv ℝ K z u) + cross (fderiv ℝ T z u) (K z) := by
  obtain ⟨F, hF, he⟩ := hasFDerivAt_cross (j.dt hz).hasFDerivAt (j.dk hz).hasFDerivAt
  rw [j.vEq, hF.fderiv, he]

private theorem cross_t_v (hz : z ∈ W) : cross (T z) (V z) = -K z := by
  rw [j.vEq, cross_cross_eq, j.orth z hz, real_inner_self_eq_norm_sq, j.unit z hz,
    one_pow, zero_smul, one_smul, zero_sub]

private theorem cross_v_k (hz : z ∈ W) : cross (V z) (K z) = (-w z) • T z := by
  rw [j.vEq, cross_swap, cross_cross_eq, j.k_dot_k, real_inner_comm (T z) (K z),
    j.orth z hz, zero_smul, sub_zero, neg_smul]

theorem vV (z : E3) (hz : z ∈ W) : fderiv ℝ V z (V z) =
    (-(w z * x z)) • T z + (-coefQ T x τ z) • K z + coefB T x τ z • V z := by
  have htk : cross (T z) (K z) = V z := by rw [j.vEq]
  rw [j.cross_deriv hz, j.vK z hz, j.vT z hz]
  simp only [cross_add_right', cross_add_left', cross_smul_right', cross_smul_left',
    cross_self_eq_zero, htk, j.cross_t_v hz, j.cross_v_k hz]
  module

theorem kV (z : E3) (hz : z ∈ W) (hl : D T l z = 0) : fderiv ℝ V z (K z) =
    (-(w z * (l z - τ z))) • T z + (-coefB T x τ z) • K z + coefH T w x τ l z • V z := by
  have htk : cross (T z) (K z) = V z := by rw [j.vEq]
  rw [j.cross_deriv hz, j.kK z hz, j.kT z hz, hl, add_zero]
  simp only [cross_add_right', cross_add_left', cross_smul_right', cross_smul_left',
    cross_self_eq_zero, htk, j.cross_t_v hz, j.cross_v_k hz]
  module

theorem vk_bracket (hl : ∀ u ∈ W, D T l u = 0) (z : E3) (hz : z ∈ W) :
    lieBracket ℝ V K z = (w z * l z) • T z + (2 * coefB T x τ z) • K z +
      (coefQ T x τ z - coefH T w x τ l z) • V z := by
  rw [lieBracket, j.vK z hz, j.kV z hz (hl z hz)]
  module

end
end QS.ResonantBand.JetFrame
