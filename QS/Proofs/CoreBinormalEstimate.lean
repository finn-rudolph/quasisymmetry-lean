module

public import QS.Proofs.CoreBinormalFrame
public import QS.Proofs.CoreVariationBound
public import QS.Proofs.CoreBinormalDirectional
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The binormal field near the core for `BinormalKernelRotation`.
On a kernel frame the unnormalized cross product equals a positive multiple
of the axis normal `e`, so the unit binormal field there is `e`. -/

public section

namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

/-- The unit binormal frame field `L = (B × ∇H)/|B × ∇H|`. -/
@[expose] noncomputable def binormalField (B : E3 → E3) (p : E3 → ℝ) (y : E3) : E3 :=
  ‖cross (B y) (gradient (totalPressure B p) y)‖⁻¹ •
    cross (B y) (gradient (totalPressure B p) y)

theorem binormal_core {B K : E3 → E3} {p Ψ : E3 → ℝ} {o e x : E3} {r c : ℝ} {Γ : Set E3}
    (fr : IsKernelFrame B K p Ψ o e r c x) (hΓ : IsAxisCircle Γ o e r) (hx : x ∈ Γ)
    (hc : 0 < c) :
    rawL B p x ≠ 0 ∧ binormalField B p x = e := by
  have hr := hΓ.2.1
  have hpos : 0 < c * (c^2 * r^2) := by positivity
  have he : ‖rawL B p x‖ = c * (c^2 * r^2) := by
    rw [rawL_core fr hΓ hx, norm_smul, hΓ.1, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
  refine ⟨norm_ne_zero_iff.mp (he ▸ hpos.ne'), ?_⟩
  change ‖rawL B p x‖⁻¹ • rawL B p x = e
  rw [he, rawL_core fr hΓ hx, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

end QS.CoreBinormal
