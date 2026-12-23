module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.FieldSimp

/-!
# Differentiation in intermediate fields

These lemmas only need an additive map satisfying Leibniz, so they apply to the
ordinary derivative on Laurent series without a choice of module structure.
The target of the derivative can be a larger intermediate field. This is needed
when differentiating the first algebraic relation among successive jets.
-/

public section

namespace QS.ActiveClock

open IntermediateField Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  {A E : IntermediateField F K} {x : K}

theorem algebraic_mono (h : A ≤ E) (hx : IsAlgebraic A x) : IsAlgebraic E x :=
  IsAlgebraic.tower_top_of_subalgebra_le (A := A.toSubalgebra) (B := E.toSubalgebra) h hx

theorem algebraic_of_mem (hx : x ∈ E) : IsAlgebraic E x :=
  mem_algebraicClosure_iff.mp ((algebraicClosure E K).algebraMap_mem (⟨x, hx⟩ : E))

/-- Transitivity for intermediate fields in a common ambient field, without
requiring that the two coefficient fields be nested. -/
theorem algebraic_descend (h : ∀ y ∈ A, IsAlgebraic E y) (hx : IsAlgebraic A x) :
    IsAlgebraic E x := by
  have hle : A ≤ (algebraicClosure E K).restrictScalars F :=
    fun y hy => mem_algebraicClosure_iff.mpr (h y hy)
  have hx' : IsAlgebraic (algebraicClosure E K) x :=
    algebraic_mono (A := A) (E := (algebraicClosure E K).restrictScalars F) hle hx
  exact (isIntegral_trans x hx'.isIntegral).isAlgebraic

theorem algebraic_adjoin_le {S : Set K} (h : ∀ y ∈ S, IsAlgebraic E y) :
    ∀ y ∈ adjoin F S, IsAlgebraic E y := by
  have hle : adjoin F S ≤ (algebraicClosure E K).restrictScalars F :=
    adjoin_le_iff.mpr (fun y hy => mem_algebraicClosure_iff.mpr (h y hy))
  exact fun _ hy => mem_algebraicClosure_iff.mp (hle hy)

theorem aeval_mem (hle : A ≤ E) (hx : x ∈ E) (p : A[X]) : aeval x p ∈ E := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact E.mul_mem (hle a.property) (pow_mem hx n)

/-- The two algebraic rules for a derivative. -/
structure IsDerivative (D : K → K) : Prop where
  add : ∀ x y, D (x + y) = D x + D y
  mul : ∀ x y, D (x * y) = D x * y + x * D y

namespace IsDerivative

variable {D : K → K} (hD : IsDerivative D)
include hD

theorem zero : D 0 = 0 := by
  have h := hD.add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem one : D 1 = 0 := by
  have h := hD.mul 1 1
  rw [one_mul, mul_one, one_mul] at h
  exact left_eq_add.mp h

theorem inv (x : K) : D x⁻¹ = -D x * x⁻¹ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx, hD.zero]
  have h := hD.mul x x⁻¹
  rw [mul_inv_cancel₀ hx, hD.one] at h
  apply mul_left_cancel₀ hx
  rw [eq_neg_of_add_eq_zero_right h.symm]
  field_simp

/-- Checking the derivative on generators suffices, including for a
field that is not itself closed under differentiation. -/
theorem adjoin_mem {S : Set K} (hle : adjoin F S ≤ E)
    (hc : ∀ c : F, D (algebraMap F K c) ∈ E) (hs : ∀ y ∈ S, D y ∈ E) :
    ∀ y ∈ adjoin F S, D y ∈ E := by
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem => exact hs _ ‹_›
  | algebraMap => exact hc _
  | add a b _ _ ha hb => rw [hD.add]; exact E.add_mem ha hb
  | inv a ha h =>
    rw [hD.inv]
    exact E.mul_mem (E.neg_mem h) (pow_mem (E.inv_mem (hle ha)) _)
  | mul a b ha hb ha' hb' =>
    rw [hD.mul]
    exact E.add_mem (E.mul_mem ha' (hle hb)) (E.mul_mem (hle ha) hb')

/-- After separating the derivative in the polynomial variable, the remaining
term involves only derivatives of coefficients and powers of the argument. -/
theorem aeval_sub_mem (hd : ∀ y ∈ A, D y ∈ E) (hx : x ∈ E) (p : A[X]) :
    D (aeval x p) - aeval x (derivative p) * D x ∈ E := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, derivative_C, map_zero, zero_mul, sub_zero]
    exact hd a a.property
  | add p q hp hq =>
    rw [map_add, hD.add, derivative_add, map_add, add_mul, add_sub_add_comm]
    exact E.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add, map_mul,
      map_mul _ (derivative _), aeval_X, hD.mul, add_mul, add_sub_add_right_eq_sub, mul_right_comm _ x, ← sub_mul]
    exact E.mul_mem ih hx

/-- Characteristic zero ensures a nonvanishing derivative in the polynomial
variable. Thus even if only the coefficients and their derivatives lie in E,
adjoining a root also suffices for its derivative. -/
theorem algebraic_mem [CharZero F] (hle : A ≤ E)
    (hd : ∀ y ∈ A, D y ∈ E) (hx : x ∈ E) (halg : IsAlgebraic A x) : D x ∈ E := by
  have hn := (minpoly.irreducible halg.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval A x)
  have hm := hD.aeval_sub_mem hd hx (minpoly A x)
  rw [minpoly.aeval, hD.zero, zero_sub] at hm
  have hm' := E.div_mem (E.neg_mem hm) (aeval_mem hle hx (derivative (minpoly A x)))
  rwa [neg_neg, mul_div_cancel_left₀ _ hn] at hm'

theorem closure_mem [CharZero F] (hd : ∀ y ∈ A, D y ∈ A) :
    ∀ y ∈ algebraicClosure A K, D y ∈ algebraicClosure A K := by
  have hle : A ≤ (algebraicClosure A K).restrictScalars F :=
    fun y hy => (algebraicClosure A K).algebraMap_mem ⟨y, hy⟩
  exact fun y hy => hD.algebraic_mem (A := A) (E := (algebraicClosure A K).restrictScalars F)
    hle (fun z hz => hle (hd z hz)) hy
    (mem_algebraicClosure_iff.mp hy)

end IsDerivative

end QS.ActiveClock
