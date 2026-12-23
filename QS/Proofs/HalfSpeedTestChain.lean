module

public import QS.Data.HalfSpeedTestConvert
public import Mathlib.Basic.Real.Basic
import QS.Lib.CertSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Arithmetic of the half-speed test in A, ω, I. The equation B = 0 supplies the relation for
eliminating ω².

* `no_zeroH`: the certificate (`QS.Data.HalfSpeedTestCert`): for `A > 1` the three lowered
  inputs in `A, r` have no common zero; the target `A²(A²-1)²(36A²+25)` is positive.
* `half_B_excluded`: if the regular half-speed test `Breg` = 1440·B (B = -(2/3)ω³(ω²S - 2)
  with r = I/ω - A, S = A(r² + 13) - 10r) and the three lower inputs Q = Q₃[0], M = 3ωC₄₂[0] -
  2AQ₄[-1], P = j₂Q₄[-1]|_{V=0} vanish at a point with A > 1, ω ≠ 0, there is a contradiction.
  Chain: one conversion `Step` per input (`QS.Data.HalfSpeedTestConvert`), then the
  certificate.

The connection to the pressure recursion on regular half-speed data is made in `HalfSpeedTest`
using `ConicFifthSlots` and the lower jets. -/

public section

namespace QS.HalfSpeed

open QS.Cert QS.Products

section Cert

/-- The half-speed target: proportional coefficients of `A²(A²-1)²(36A²+25)`. -/
private theorem half_poly {y c2 c4 c6 c8 : ℝ} (hy : 1 < y) (h8 : c8 ≠ 0) (h2 : 36 * c2 = 25 * c8)
    (h4 : 36 * c4 = -14 * c8) (h6 : 36 * c6 = -47 * c8)
    (h : (c2 * y ^ 2 + (c4 * y ^ 4 + (c6 * y ^ 6 + c8 * y ^ 8))) * 1 = 0) : False := by
  have key : c8 * (y ^ 2 * (y ^ 2 - 1) ^ 2 * (36 * y ^ 2 + 25)) = 0 := by
    linear_combination 36 * h - y ^ 2 * h2 - y ^ 4 * h4 - y ^ 6 * h6
  have hp : 0 < y ^ 2 * (y ^ 2 - 1) ^ 2 * (36 * y ^ 2 + 25) := by
    have : 0 < (y ^ 2 - 1) ^ 2 := pow_pos (by nlinarith) 2
    have h0 : 0 < y := by linarith
    positivity
  rcases mul_eq_zero.mp key with h | h
  · exact h8 h
  · exact hp.ne' h

/-- Certificate half, both wave choices: no common zero for `A > 1`. -/
theorem no_zeroH (x : ℕ → ℝ) (hA : 1 < x 0) (hQ : eval x inHQ = 0) (hM : eval x inHM = 0)
    (hP : eval x inHP = 0) : False := by
  have h := checkSum_sound x sumH checkH
  simp only [sumH, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hQ, hM, hP,
    mul_zero, zero_add, add_zero, eval_cons, eval_nil] at h
  rw [mono_lt_256 x (by norm_num : 2 < 256), mono_lt_256 x (by norm_num : 4 < 256),
    mono_lt_256 x (by norm_num : 6 < 256), mono_lt_256 x (by norm_num : 8 < 256)] at h
  simp only [mono_zero, mul_one] at h
  push_cast at h
  exact half_poly hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

end Cert

/-- The point of the raw inputs: A, A⁻¹, ω, ω⁻¹, I, V (`QS.Products.unitPoint`). -/
@[expose] noncomputable def pt1 (A ω I V : ℝ) : ℕ → ℝ := unitPoint A ω I [V]

/-- The point of the conversion: A, A⁻¹, ω, ω⁻¹, I, A, r = I/ω - A. -/
private noncomputable def pt2 (A ω I : ℝ) : ℕ → ℝ := unitPoint A ω I [A, I / ω - A]

private theorem eA (A ω I : ℝ) : eval (pt2 A ω I) relA = 0 := by
  simp [relA, mono_eq_prod8, Finset.prod_range_succ, digit, pt2]

private theorem er (A ω I : ℝ) (hω : ω ≠ 0) : eval (pt2 A ω I) relr = 0 := by
  simp [relr, mono_eq_prod8, Finset.prod_range_succ, digit, pt2]
  field_simp
  ring

private theorem eB (A ω I V : ℝ) (hω : ω ≠ 0) (hB : eval (pt1 A ω I V) Breg = 0) :
    eval (pt2 A ω I) relB = 0 := by
  have h : eval (pt2 A ω I) relB * (-960 * ω ^ 3) = eval (pt1 A ω I V) Breg := by
    simp [relB, Breg, mono_eq_prod8, Finset.prod_range_succ, digit, pt1, pt2]
    field_simp
    ring
  rw [hB] at h
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact absurd h (by positivity)

private theorem agree (A ω I V : ℝ) : ∀ i < 5, pt1 A ω I V i = pt2 A ω I i :=
  unitPoint_agree A ω I _ _

/-- **Regular half-speed exclusion, arithmetic part.** For A > 1, ω ≠ 0 the regular test `B`
and the lower inputs `Q, M, P` cannot all vanish. -/
theorem half_B_excluded (A ω I V : ℝ) (hA : 1 < A) (hω : ω ≠ 0) (hB : eval (pt1 A ω I V) Breg = 0)
    (hQ : eval (pt1 A ω I V) rawQ = 0) (hM : eval (pt1 A ω I V) rawM = 0)
    (hP : eval (pt1 A ω I V) rawP = 0) : False := by
  have hA0 : A ≠ 0 := by positivity
  obtain ⟨u01, u23⟩ : pt2 A ω I 0 * pt2 A ω I 1 = 1 ∧ pt2 A ω I 2 * pt2 A ω I 3 = 1 :=
    unitPoint_units I _ hA0 hω
  have h1 := eA A ω I
  have h2 := er A ω I hω
  have h3 := eB A ω I V hω hB
  have q' := Step.sound_below cQ _ _ 5 cQ_check rawQ_below (agree A ω I V) u01 u23 hQ
    (by simp [cQ, h1, h2, h3]) (by simp [cQ, mono_zero]) (by simp [cQ])
  have m' := Step.sound_below cM _ _ 5 cM_check rawM_below (agree A ω I V) u01 u23 hM
    (by simp [cM, h1, h2, h3]) (by simp [cM, mono_zero]) (by simp [cM])
  have p' := Step.sound_below cP _ _ 5 cP_check rawP_below (agree A ω I V) u01 u23 hP
    (by simp [cP, h1, h2, h3]) (by simp [cP, mono_zero]) (by simp [cP])
  simp only [cQ, cM, cP] at q' m' p'
  rw [eval_liftP] at q' m' p'
  exact no_zeroH _ (by simpa [pt2] using hA) q' m' p'

end QS.HalfSpeed
