module

public import QS.Data.ThirdSpeedExclusionConvert
public import Mathlib.Basic.Real.Basic
import QS.Lib.CertSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Arithmetic of `ThirdSpeedExclusion` in A, ω, I for the type 4/3 conic.
The cubic wave enters before order four with shear off.

* `no_zeroT`: the certificate for third speed (`QS.Data.ThirdSpeedExclusionCert`): for `A > 1`
  the three lowered inputs in `A, r` have no common zero; the target `A⁷(A²-1)²` is positive.
* `third_excluded`: if the four inputs Q₂[-1] (`rawQ2`), Q₃[-1], Q₄[-1], Q₄[0] vanish at a
  point with A > 1, ω ≠ 0, there is a contradiction. Q₂[-1] = 0 is ω²(9Ar² + A - 18r) = 27/4
  with r = I/ω - A/3. Chain: one conversion `Step` per input
  (`QS.Data.ThirdSpeedExclusionConvert`), then the certificate.

The lower jets on the 4/3 conic with the Z² wave give these inputs in `ThirdSpeedExclusion`. -/

public section

namespace QS.ThirdSpeed

open QS.Cert QS.Products

section Cert

/-- The 4/3 target: proportional coefficients of `A⁷(A²-1)²`. -/
private theorem third_poly {y c7 c9 c11 : ℝ} (hy : 1 < y) (h11 : c11 ≠ 0) (h7 : c7 = c11)
    (h9 : c9 = -2 * c11) (h : (c7 * y ^ 7 + (c9 * y ^ 9 + c11 * y ^ 11)) * 1 = 0) : False := by
  have key : c11 * (y ^ 7 * (y ^ 2 - 1) ^ 2) = 0 := by
    linear_combination h - y ^ 9 * h9 - y ^ 7 * h7
  have hp : 0 < y ^ 7 * (y ^ 2 - 1) ^ 2 := by
    have : 0 < (y ^ 2 - 1) ^ 2 := pow_pos (by nlinarith) 2
    have h0 : 0 < y := by linarith
    positivity
  rcases mul_eq_zero.mp key with h | h
  · exact h11 h
  · exact hp.ne' h

/-- The 4/3 high cubic certificate rules out a common zero for `A > 1`. -/
theorem no_zeroT (x : ℕ → ℝ) (hA : 1 < x 0) (hQ : eval x inTQ = 0) (hR : eval x inTR = 0)
    (hS : eval x inTS = 0) : False := by
  have h := checkSum_sound x sumT checkT
  simp only [sumT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hQ, hR, hS,
    mul_zero, zero_add, add_zero, eval_cons, eval_nil] at h
  rw [mono_lt_256 x (by norm_num : 7 < 256), mono_lt_256 x (by norm_num : 9 < 256),
    mono_lt_256 x (by norm_num : 11 < 256)] at h
  simp only [mono_zero, mul_one] at h
  push_cast at h
  exact third_poly hA (by norm_num) (by norm_num) (by norm_num) h

end Cert

/-- The point of the raw inputs: A, A⁻¹, ω, ω⁻¹, I (`QS.Products.unitPoint`, V = 0). -/
@[expose] noncomputable def pt1 (A ω I : ℝ) : ℕ → ℝ := unitPoint A ω I []

/-- The point of the conversion: A, A⁻¹, ω, ω⁻¹, I, A, r = I/ω - A/3. -/
private noncomputable def pt2 (A ω I : ℝ) : ℕ → ℝ := unitPoint A ω I [A, I / ω - A / 3]

private theorem eA (A ω I : ℝ) : eval (pt2 A ω I) relA = 0 := by
  simp [relA, mono_eq_prod8, Finset.prod_range_succ, digit, pt2]

private theorem er (A ω I : ℝ) (hω : ω ≠ 0) : eval (pt2 A ω I) relr = 0 := by
  simp [relr, mono_eq_prod8, Finset.prod_range_succ, digit, pt2]
  field_simp
  ring

/-- Q₂[-1] = 0 gives relB = 0: at r = I/ω - A/3, rawQ2 = 4ω²·relB. -/
private theorem eB (A ω I : ℝ) (hω : ω ≠ 0) (hQ2 : eval (pt1 A ω I) rawQ2 = 0) :
    eval (pt2 A ω I) relB = 0 := by
  have h : eval (pt2 A ω I) relB * (4 * ω ^ 2) = eval (pt1 A ω I) rawQ2 := by
    simp [relB, rawQ2, mono_eq_prod8, Finset.prod_range_succ, digit, pt1, pt2]
    field_simp
    ring
  rw [hQ2] at h
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact absurd h (by positivity)

private theorem agree (A ω I : ℝ) : ∀ i < 5, pt1 A ω I i = pt2 A ω I i :=
  unitPoint_agree A ω I _ _

/-- **Third-speed exclusion, arithmetic part.** For A > 1, ω ≠ 0 the four inputs Q₂[-1], Q₃[-1],
Q₄[-1], Q₄[0] cannot all vanish. -/
theorem third_excluded (A ω I : ℝ) (hA : 1 < A) (hω : ω ≠ 0) (hQ2 : eval (pt1 A ω I) rawQ2 = 0)
    (hQ : eval (pt1 A ω I) rawQ = 0) (hR : eval (pt1 A ω I) rawR = 0)
    (hS : eval (pt1 A ω I) rawS = 0) : False := by
  have hA0 : A ≠ 0 := by positivity
  obtain ⟨u01, u23⟩ : pt2 A ω I 0 * pt2 A ω I 1 = 1 ∧ pt2 A ω I 2 * pt2 A ω I 3 = 1 :=
    unitPoint_units I _ hA0 hω
  have h1 := eA A ω I
  have h2 := er A ω I hω
  have h3 := eB A ω I hω hQ2
  have q' := Step.sound_below cQ _ _ 5 cQ_check rawQ_below (agree A ω I) u01 u23 hQ
    (by simp [cQ, h1, h2, h3]) (by simp [cQ, mono_zero]) (by simp [cQ])
  have r' := Step.sound_below cR _ _ 5 cR_check rawR_below (agree A ω I) u01 u23 hR
    (by simp [cR, h1, h2, h3]) (by simp [cR, mono_zero]) (by simp [cR])
  have s' := Step.sound_below cS _ _ 5 cS_check rawS_below (agree A ω I) u01 u23 hS
    (by simp [cS, h1, h2, h3]) (by simp [cS, mono_zero]) (by simp [cS])
  simp only [cQ, cR, cS] at q' r' s'
  rw [eval_liftP] at q' r' s'
  exact no_zeroT _ (by simpa [pt2] using hA) q' r' s'

end QS.ThirdSpeed
