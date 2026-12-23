module

public import QS.Lib.AngularDetDefs
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The first factor of the angular determinant for `ZeroPairingJoin` In the scaled degree count the top coefficient `a_21` of the angular polynomial is, up to sign,
the product of two determinants. The first is
`det [L_f M_f^3; L_f M_f^4; L_f M_f^5; L_f M_f^6]`, where `M_f` is the invertible fast block
of the leading matrix in the columns `(y, d, u, e)` and `L_f` is the first fast row.

Rows act on the right by `C ↦ C M`. In the columns `(y, d, u, e)`
`M_f` sends `y' = β d + a u`, `d' = e`, `u' = B y`, `e' = a B d + J u` with `a = A χ`, `B = B_0`.

This file proves, over any commutative ring, the closed form
`det [L M^(s+i)]_{i<4} = B Q(x,z)^2 (det M)^s`, `det M = -B Δ`, `Δ = β J - a^2 B`,
`Q = J x^2 - β B z^2`, for every row `L = (0, x, z, 0)`, and for the first fast row
`Q(L_f) = 16 Δ B (β B f^2 Ŝ^2 - J m^2)`. Over an ordered field with `B < 0 < β J` the first
factor vanishes exactly when both `Ŝ` and `m` vanish, provided `f ≠ 0`. The proof factors
through `det_mul` (the shift by `M^s`) and the block structure of the Krylov rows (`(d,u)`
rows and `(y,e)` rows alternate), so its cost does not depend on how the entries are
represented. The definitions are in `QS/Lib/AngularDetDefs.lean`.
-/

public section

namespace QS.AngularDet

open Matrix

variable {R : Type*} [CommRing R]

/-- Shifting the rows by `s` powers is right multiplication by `M^s`. -/
theorem shiftedKrylov_eq_mul (M : Matrix (Fin 4) (Fin 4) R) (L : Fin 4 → R) (s : ℕ) :
    shiftedKrylov M L s = shiftedKrylov M L 0 * M ^ s := by
  ext i j
  rw [mul_apply_eq_vecMul]
  show (L ᵥ* M ^ (s + (i : ℕ))) j = ((L ᵥ* M ^ (0 + (i : ℕ))) ᵥ* M ^ s) j
  rw [vecMul_vecMul, ← pow_add, zero_add, add_comm]

theorem det_shiftedKrylov (M : Matrix (Fin 4) (Fin 4) R) (L : Fin 4 → R) (s : ℕ) :
    (shiftedKrylov M L s).det = (shiftedKrylov M L 0).det * M.det ^ s := by
  rw [shiftedKrylov_eq_mul, det_mul, det_pow]

theorem det_fastBlock (β a B J : R) : (fastBlock β a B J).det = -B * fastDelta β a B J := by
  simp [fastBlock, fastDelta, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem duRow_vecMul (β a B J x z : R) : duRow x z ᵥ* fastBlock β a B J = yeRow (z * B) x := by
  ext j
  fin_cases j <;> simp [duRow, yeRow, fastBlock, vecMul, dotProduct, Fin.sum_univ_succ]

theorem yeRow_vecMul (β a B J p q : R) :
    yeRow p q ᵥ* fastBlock β a B J = duRow (p * β + q * (a * B)) (p * a + q * J) := by
  ext j
  fin_cases j <;> simp [duRow, yeRow, fastBlock, vecMul, dotProduct, Fin.sum_univ_succ]

/-- The Krylov matrix `[L; L M; L M^2; L M^3]` for `L = (0, x, z, 0)`, written out. -/
theorem shiftedKrylov_zero (β a B J x z : R) :
    shiftedKrylov (fastBlock β a B J) (duRow x z) 0 =
      let x' := z * B * β + x * (a * B)
      let z' := z * B * a + x * J
      Matrix.of ![duRow x z, yeRow (z * B) x, duRow x' z', yeRow (z' * B) x'] := by
  ext i j
  fin_cases i
  · simp [shiftedKrylov]
  · simp [shiftedKrylov, duRow_vecMul]
  · simp [shiftedKrylov, pow_succ, ← vecMul_vecMul, duRow_vecMul, yeRow_vecMul]
  · simp [shiftedKrylov, pow_succ, ← vecMul_vecMul, duRow_vecMul, yeRow_vecMul]

/-- The Krylov determinant of a `(d, u)` row: `det [L; L M; L M^2; L M^3] = B Q^2`. -/
theorem det_krylov (β a B J x z : R) :
    (shiftedKrylov (fastBlock β a B J) (duRow x z) 0).det = B * krylovQuad β B J x z ^ 2 := by
  rw [shiftedKrylov_zero]
  simp [duRow, yeRow, krylovQuad, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The general shifted closed form: `det [L M^(s+i)]_{i<4} = B Q^2 (-B Δ)^s`. -/
theorem det_shiftedKrylov_fastBlock (β a B J x z : R) (s : ℕ) :
    (shiftedKrylov (fastBlock β a B J) (duRow x z) s).det =
      B * krylovQuad β B J x z ^ 2 * (-B * fastDelta β a B J) ^ s := by
  rw [det_shiftedKrylov, det_krylov, det_fastBlock]

/-- For rows `j = 3, …, 6` the first factor of `a_21` is `-B^4 Δ^3 Q^2`. -/
theorem firstFactor_eq (β a B J x z : R) :
    (shiftedKrylov (fastBlock β a B J) (duRow x z) 3).det =
      -(B ^ 4 * fastDelta β a B J ^ 3 * krylovQuad β B J x z ^ 2) := by
  rw [det_shiftedKrylov_fastBlock]
  ring

/-- `Q(L_f) = 16 Δ B (β B f^2 Ŝ^2 - J m^2)`: the cross terms cancel. -/
theorem krylovQuad_firstRow (β a B J f S m : R) :
    krylovQuad β B J (-4 * (f * B * S * β + m * (a * B))) (-4 * (f * B * S * a + m * J)) =
      16 * fastDelta β a B J * B * (β * B * f ^ 2 * S ^ 2 - J * m ^ 2) := by
  simp only [krylovQuad, fastDelta]
  ring

/-- At the first fast row the first factor is `-256 B^6 Δ^5 (β B f^2 Ŝ^2 - J m^2)^2`. -/
theorem firstFactor_firstRow (β a B J f S m : R) :
    (shiftedKrylov (fastBlock β a B J) (firstRow β a B J f S m) 3).det =
      -(256 * B ^ 6 * fastDelta β a B J ^ 5 * (β * B * f ^ 2 * S ^ 2 - J * m ^ 2) ^ 2) := by
  rw [firstRow, firstFactor_eq, krylovQuad_firstRow]
  ring

/-- A common factor `t` of `Ŝ` and `m` comes out as `t^4`. Taking `t = ξ^a` gives transverse order
`4a` from the common power. -/
theorem firstFactor_firstRow_homog (β a B J f S m t : R) :
    (shiftedKrylov (fastBlock β a B J) (firstRow β a B J f (t * S) (t * m)) 3).det =
      t ^ 4 * (shiftedKrylov (fastBlock β a B J) (firstRow β a B J f S m) 3).det := by
  rw [firstFactor_firstRow, firstFactor_firstRow]
  ring

end QS.AngularDet

namespace QS.AngularDet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem fastDelta_pos {β a B J : K} (hB : B < 0) (hβJ : 0 < β * J) : 0 < fastDelta β a B J := by
  have : 0 ≤ a ^ 2 * (-B) := mul_nonneg (sq_nonneg a) (by linarith)
  simp only [fastDelta]; linarith

/-- **The first factor vanishes exactly when `m = Ŝ = 0`** (for `f ≠ 0`, `B < 0 < β J`). -/
theorem firstFactor_firstRow_eq_zero_iff {β a B J f S m : K} (hB : B < 0) (hβJ : 0 < β * J)
    (hf : f ≠ 0) :
    (shiftedKrylov (fastBlock β a B J) (firstRow β a B J f S m) 3).det = 0 ↔ S = 0 ∧ m = 0 := by
  have hΔ := fastDelta_pos (a := a) hB hβJ
  have hβ : β ≠ 0 := by rintro rfl; simp at hβJ
  constructor
  · intro h
    rw [firstFactor_firstRow, neg_eq_zero] at h
    have hW : β * B * f ^ 2 * S ^ 2 - J * m ^ 2 = 0 := by
      have h6 : (256 : K) * B ^ 6 * fastDelta β a B J ^ 5 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hB.ne)) (pow_ne_zero 5 hΔ.ne')
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_left h6)
    -- multiply by `-β`: `β^2 (-B) f^2 S^2 + (β J) m^2 = 0`, a sum of two nonnegative terms
    have key : β ^ 2 * (-B) * f ^ 2 * S ^ 2 + (β * J) * m ^ 2 = 0 := by
      linear_combination (-β) * hW
    have h1 : 0 ≤ β ^ 2 * (-B) * f ^ 2 * S ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg β) (by linarith)) (sq_nonneg f)) (sq_nonneg S)
    have h2 : 0 ≤ (β * J) * m ^ 2 := by positivity
    have hS : β ^ 2 * (-B) * f ^ 2 * S ^ 2 = 0 := by linarith
    have hm : (β * J) * m ^ 2 = 0 := by linarith
    have hc : β ^ 2 * (-B) * f ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) (by linarith)) (pow_ne_zero 2 hf)
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp hS).resolve_left hc),
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp hm).resolve_left hβJ.ne')⟩
  · rintro ⟨rfl, rfl⟩
    rw [firstFactor_firstRow]
    ring

end QS.AngularDet
