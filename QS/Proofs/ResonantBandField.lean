module

public import QS.Defs.AngularAction
public import QS.Defs.RotationMatch
import QS.Proofs.ResonantBandPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The field direction in `ResonantAzimuthal`. At a point of zero speed with pairing `c ≠ 0`,
`F K = c B` and `B · K = c`. If `K` is the rotation field `R` there, then `B = (F/c) R`,
`(F/c) ‖R‖² = c`, so `F = c² / ‖R‖²` and `B = (c / ‖R‖²) R`. -/

public section

namespace QS.ResonantBand

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- `B = (c / ‖R‖²) R` where the generator is the rotation field `R`. -/
theorem field_eq_azimuthal (hact : IsRegularAngularAction V B s I Φ K Ψ A a) {x : E3}
    (hx : x ∈ V) (ha : a (s x) = 0) {c : ℝ} (hc : A (s x) = c) (hc0 : c ≠ 0) {o e : E3}
    (hKx : K x = rotationField o e x) :
    B x = (c / ‖rotationField o e x‖ ^ 2) • rotationField o e x := by
  set R := rotationField o e x with hRdef
  have hR : R ≠ 0 := hKx ▸ hact.action.nonzero x hx
  have hR2 : ‖R‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hR)
  set F := strengthSq B x with hFdef
  have h1 : F • R = c • B x := by
    rw [← hKx, ← hc]
    exact strength_smul_generator hact hx ha
  have hB : B x = (F / c) • R := by
    rw [div_eq_inv_mul, mul_smul, h1, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have h2 : inner ℝ (B x) R = c := by
    rw [← hKx, ← hc]
    exact hact.pairing x hx
  rw [hB, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real] at h2
  have hF : F = c ^ 2 / ‖R‖ ^ 2 := by
    field_simp at h2 ⊢
    linear_combination h2
  rw [hB, hF]
  congr 1
  field_simp

end QS.ResonantBand
