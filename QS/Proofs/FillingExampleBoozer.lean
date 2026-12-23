module

public import QS.Defs.LeafAngles
public import QS.Defs.Marking
public import QS.Proofs.FillingExampleCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Algebra.Module.Basic

/-! Generic facts on joint charts and windings for the explicit fillings. -/

@[expose] public section

namespace QS.FillingExample

open Real

theorem cross_add_right (v w w' : E3) : cross v (w + w') = cross v w + cross v w' := by
  apply ext3 <;> simp only [cross_apply0, cross_apply1, cross_apply2, PiLp.add_apply] <;> ring

theorem cross_smul_right (v w : E3) (k : ℝ) : cross v (k • w) = k • cross v w := by
  apply ext3 <;> simp only [cross_apply0, cross_apply1, cross_apply2, PiLp.smul_apply,
    smul_eq_mul] <;> ring

theorem cross_zero_right (v : E3) : cross v 0 = 0 := by
  have := cross_smul_right v 0 0
  simpa using this

/-- Two constant Boozer rows with nonzero determinant make the differential injective. -/
theorem injective_of_boozer {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3} {bθ bφ cθ cφ : ℝ}
    (h1 : HasBoozerCoefficients B s X (1, 0) bθ cθ)
    (h2 : HasBoozerCoefficients B s X (0, 1) bφ cφ) (hdet : bθ * cφ - bφ * cθ ≠ 0)
    (u : ℝ × ℝ) : Function.Injective (fderiv ℝ X u) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨hb1, hc1⟩ := h1 u
  obtain ⟨hb2, hc2⟩ := h2 u

  set L := fderiv ℝ X u
  have hL : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have e1 : v.1 * bθ + v.2 * bφ = 0 := by
    have := congrArg (inner ℝ (B (X u))) hL
    rw [hv, inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right, hb1,
      hb2] at this
    linarith
  have e2 : v.1 * cθ + v.2 * cφ = 0 := by
    have := congrArg (fun w => inner ℝ (gradient s (X u)) (cross (B (X u)) w) /
      ‖gradient s (X u)‖ ^ 2) hL
    rw [hv, cross_zero_right, inner_zero_right, zero_div, cross_add_right, cross_smul_right,
      cross_smul_right, inner_add_right, inner_smul_right, inner_smul_right, add_div,
      mul_div_assoc, mul_div_assoc, hc1, hc2] at this
    linarith
  have h1' : v.1 * (bθ * cφ - bφ * cθ) = 0 := by linear_combination cφ * e1 - bφ * e2
  have h2' : v.2 * (bθ * cφ - bφ * cθ) = 0 := by linear_combination bθ * e2 - cθ * e1
  have z1 := (mul_eq_zero.1 h1').resolve_right hdet
  have z2 := (mul_eq_zero.1 h2').resolve_right hdet
  ext <;> simp [z1, z2]

/-! ### Windings -/

theorem hasWinding_const_angle {h : ℝ → ℝ × ℝ} (hc : ContinuousOn h (Set.Icc 0 (2 * π)))
    (hper : h (2 * π) = h 0) {ρf : ℝ → ℝ} (hρ : ∀ u, 0 < ρf u) (a0 : ℝ)
    (hh : ∀ u, h u = (ρf u * cos a0, ρf u * sin a0)) : HasWinding h 0 :=
  ⟨hc, hper, fun _ => a0, continuousOn_const, by simp, fun u _ => ⟨ρf u, hρ u, hh u⟩⟩

theorem hasWinding_circle {h : ℝ → ℝ × ℝ} {P : ℝ} (hP : 0 < P)
    (hh : ∀ u, h u = (P * cos u, P * sin u)) : HasWinding h 1 := by
  have hfun : h = fun u => (P * cos u, P * sin u) := funext hh
  refine ⟨?_, ?_, fun u => u, continuousOn_id, by simp, fun u _ => ⟨P, hP, hh u⟩⟩
  · rw [hfun]; fun_prop
  · rw [hh, hh]; simp

end QS.FillingExample
