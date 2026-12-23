module

public import QS.Lib.MomentFieldDeriv
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.FinCases

/-!
# Algebraic elements and derivations

* `IsRealDeriv.aeval_eq`: `D (p(z)) = Σ D(cₙ) zⁿ + p'(z) D z` for `p` with coefficients in an
  intermediate field;
* `isAlgebraic_of_not_algebraicIndependent`: if `w` is transcendental and `m, w` are dependent,
  `m` is algebraic over `ℝ[w]`;
* `mem_algebraicClosure_of_sq`: the relative algebraic closure `algebraicClosure k K` contains
  every root `z` of `a z² = b` with `a ≠ 0`, `a, b` in it.
-/

@[expose] public section

namespace QS.MomentField

open Polynomial

variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K}

/-- The derivative of `p(z)` for `p` with coefficients in an intermediate field `C`. -/
theorem IsRealDeriv.aeval_eq (hD : IsRealDeriv D) {C : IntermediateField ℝ K} (p : C[X])
    (z : K) :
    D (aeval z p) = p.sum (fun n c => D (c : K) * z ^ n) + aeval z (derivative p) * D z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hD.add, hp, hq, derivative_add, map_add, Polynomial.sum_add_index]
    · ring
    · intro i
      simp [hD.zero]
    · intro i b₁ b₂
      simp only [IntermediateField.coe_add, hD.add, add_mul]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, hD.mul, Polynomial.sum_monomial_index]
    · rcases n with _ | n
      · simp [hD.one]
      · rw [hD.pow]
        simp only [map_mul, map_natCast, Nat.add_sub_cancel, IntermediateField.algebraMap_apply]
        push_cast
        ring
    · simp [hD.zero]

/-- If `w` is transcendental over `ℝ` and `m, w` are algebraically dependent, `m` is algebraic
over `ℝ[w]`. -/
theorem isAlgebraic_of_not_algebraicIndependent {m w : K} (hw : Transcendental ℝ w)
    (hdep : ¬AlgebraicIndependent ℝ ![m, w]) : IsAlgebraic (Algebra.adjoin ℝ ({w} : Set K)) m := by
  by_contra hm
  apply hdep
  have h1 : AlgebraicIndepOn ℝ ![m, w] {1} := by
    unfold AlgebraicIndepOn
    rw [algebraicIndependent_unique_type_iff]
    simpa using hw
  have hm' : Transcendental (Algebra.adjoin ℝ (![m, w] '' {1})) (![m, w] 0) := by
    rw [Set.image_singleton]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hm
  have h2 := h1.insert hm'
  have e : (insert 0 {1} : Set (Fin 2)) = Set.univ := by
    ext i
    fin_cases i <;> simp
  rw [e] at h2
  exact AlgebraicIndepOn.univ.mp h2

/-- A root of `a z² = b` with `a ≠ 0` and `a, b` algebraic over `k` is algebraic over `k`. -/
theorem mem_algebraicClosure_of_sq {k : IntermediateField ℝ K} {a b z : K}
    (ha : a ∈ algebraicClosure k K) (hb : b ∈ algebraicClosure k K) (ha0 : a ≠ 0)
    (h : a * z ^ 2 = b) : z ∈ algebraicClosure k K := by
  set A := algebraicClosure k K
  have hz : IsAlgebraic A z := by
    refine ⟨C (⟨a, ha⟩ : A) * X ^ 2 - C ⟨b, hb⟩, ?_, ?_⟩
    · intro h0
      have := congrArg (fun p => p.coeff 2) h0
      simp only [coeff_sub, coeff_C_mul_X_pow, coeff_C, coeff_zero] at this
      norm_num at this
      exact ha0 (by simpa using congrArg Subtype.val this)
    · simp [h]
  exact mem_algebraicClosure_iff'.mpr (isIntegral_trans z hz.isIntegral)

end QS.MomentField
