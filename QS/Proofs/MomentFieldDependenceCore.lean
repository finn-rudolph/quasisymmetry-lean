module

public import QS.Proofs.MomentFieldDependenceChart
import QS.Proofs.MomentFieldDependenceAffine
import QS.Proofs.MomentFieldDependenceRoot
import QS.Lib.MomentFieldCoefficientConst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No chart over `m = ∞`

`IsChart.false`: the leading equation makes `r G G''` constant. Then
`leading_coeff_alternatives` leaves `G = s + t r` with `J_{2ℓ} = s t`, or `G² = -4 c r` with
`J_{2ℓ} = 0`. The comparison in degree `3ℓ` excludes `3ℓ = n` (a cubic in `r` against a linear
one in the affine case, `W_n ≠ 0` in the square-root case) and gives `s t = 0`. The three
shapes are excluded in `MomentFieldDependenceAffine` and `MomentFieldDependenceRoot`.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {L κ : Type*} [Field L] [Algebra ℝ L] [Field κ] [Algebra ℝ κ]

namespace IsChart

variable [hL : CharZero L] [hκ : CharZero κ] {ord : L → ℚ} {coef : ℚ → L → κ} {δ : κ → κ}
  {d : L → L} {E K₀ σ μ a b : ℝ} {n : ℚ} {I r w Y N e Φ W : L}

/-- The chart data are contradictory. -/
theorem false (hX : IsChart ord coef δ d E K₀ σ μ a b n I r w Y N e Φ W) : False := by
  have hδ := hX.hδ
  have hk : ∀ c ∈ IntermediateField.adjoin ℝ ({coef 0 I} : Set κ), δ c = 0 :=
    hδ.forall_mem_adjoin_I hX.delta_iota
  have hGalg := isAlgebraic_adjoin_I (hX.alg (ord Y) Y)
  have hω0 := hX.coef_w_ne
  have hι0 := hX.iota_ne
  have hG0 := hX.G_ne
  have h10 := hX.eq10
  have h3 := hX.three_le
  rcases hδ.leading_coeff_alternatives hk hX.delta_rho hGalg hG0 hX.eq9 with
    ⟨hdd, hs, hG, hJ⟩ | ⟨hc0, hsq, hJ⟩
  · -- `G = s + t ρ` with `s = G - ρ G'`, `t = G'`, `J_{2ℓ} = s t`
    set G := coef (ord Y) Y with hGdef
    set ρ := coef 0 r with hρdef
    set s := G - ρ * δ G with hsdef
    set t := δ G with htdef
    have hst' : δ (s * t) = 0 := by rw [hδ.mul, hs, hdd]; ring
    have hinv : δ (coef 0 w)⁻¹ = 4 * ((coef 0 w)⁻¹) ^ 2 := by
      rw [hδ.inv hω0, hX.delta_omega]
      ring
    rw [hJ, hδ.mul, hst', hinv] at h10
    rcases lt_or_eq_of_le h3 with hlt | heq
    · rw [hX.hc.coef_eq_zero_of_ordGe hX.W_ge hlt, mul_zero] at h10
      have hst : s * t = 0 := by
        have h' : (s * t) * (4 * ((coef 0 w)⁻¹) ^ 2 * (coef 0 I * G)) = 0 := by
          linear_combination h10
        rcases mul_eq_zero.mp h' with h | h
        · exact h
        · exfalso
          exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (inv_ne_zero hω0)))
            (mul_ne_zero hι0 hG0) h
      exact hX.affine_false hs hdd hG hst
    · rw [heq, hX.W_coef, hX.coef_w] at h10
      rw [hX.coef_w] at hω0
      refine hδ.affine_false hX.delta_rho (X := 4 * s * t * coef 0 I) (s := s) (t := t) (E := E)
        (a := a)
        (by simp only [hδ.mul, hδ.ofNat, hX.delta_iota, hs, hdd]; ring)
        hs hdd hX.b_ne ?_
      rw [← hG]
      have hωi := mul_inv_cancel₀ hω0
      linear_combination (4 * (algebraMap ℝ κ E - coef 0 r)) ^ 2 * h10 +
        (-4 * s * t * coef 0 I * G * (4 * (algebraMap ℝ κ E - coef 0 r) *
          (4 * (algebraMap ℝ κ E - coef 0 r))⁻¹ + 1)) * hωi
  · -- `G² = -4 c ρ`, `J_{2ℓ} = 0`: the comparison forces `3ℓ > n`
    rw [hJ, zero_mul, hδ.zero, zero_mul] at h10
    rcases lt_or_eq_of_le h3 with hlt | heq
    · have hc : δ (coef 0 r * coef (ord Y) Y * δ (δ (coef (ord Y) Y))) = 0 := hX.eq9
      exact hX.root_false hc hc0 hsq rfl hlt
    · rw [heq] at h10
      have hW := hX.W_ne_ord
      have := hX.hc.lead W hW.1
      rw [hW.2] at this
      exact this (by linear_combination h10 / 64)

end IsChart

end QS.PeriodicMoment
