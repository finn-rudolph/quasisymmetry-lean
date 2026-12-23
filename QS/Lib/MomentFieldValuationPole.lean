module

public import QS.Lib.MomentFieldOrder
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
import QS.Lib.MomentFieldValuationGeneral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Places at infinity and at finite points of a transcendental element

* `isOrder_neg_intDegree`: the order at infinity `f ↦ -deg f` of the rational function field
  `F(X)` (`deg = deg num - deg denom`).
* `exists_isOrder_pole`: if `z ∈ K` is transcendental over a field `k` (any `k`-algebra structure
  on `K`), some order of `K` is trivial on `k` and has `ord z = -1`.
* `IsOrder.ord_aeval`: an order trivial on `k` with `ord z = -1` is `-deg` on `k[z]`, so its
  restriction to `k(z)` is the order at infinity (and `k[z] → K` is injective).
* `IsOrder.ge_sum`: a finite sum of elements of order `≥ q` has order `≥ q`.

Proof of `exists_isOrder_pole`. `φ : k(X) → K`, `X ↦ z`, is a field embedding (`z`
transcendental); the order at infinity of `k(X)` (trivial on `k`, `-1` at `X`) extends to `K`
along `φ` (`exists_isOrder_extend_general`, `MomentFieldValuationGeneral`). The values on
`φ k(X)` are integers, those on `K` rational.
-/

public section

namespace QS.MomentField

open Polynomial

/-- The order at infinity of rational functions, `f ↦ -deg f`. -/
theorem isOrder_neg_intDegree (F : Type*) [Field F] :
    IsOrder (fun f : RatFunc F => -(f.intDegree : ℚ)) where
  mul a b ha hb := by
    simp only [RatFunc.intDegree_mul ha hb, Int.cast_add]
    ring
  add a b _ _ hab := by
    have h : ((a + b).intDegree : ℚ) ≤ max (a.intDegree : ℚ) (b.intDegree : ℚ) := by
      exact_mod_cast RatFunc.intDegree_add_le hab
    rw [min_neg_neg]
    linarith

variable {K : Type*} [Field K]

/-- **A pole at infinity.** If `z` is transcendental over `k`, some order of `K` is trivial on
`k` and has `ord z = -1`: the order at infinity of `k(z)`, extended to `K`. -/
theorem exists_isOrder_pole {k : Type*} [Field k] [Algebra k K] {z : K}
    (hz : Transcendental k z) :
    ∃ ord : K → ℚ, IsOrder ord ∧ (∀ c : k, c ≠ 0 → ord (algebraMap k K c) = 0) ∧
      ord z = -1 := by
  have hinj : Function.Injective (aeval z : k[X] →ₐ[k] K) := transcendental_iff_injective.mp hz
  set φ : RatFunc k →+* K := RatFunc.liftRingHom (aeval z : k[X] →ₐ[k] K).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)
  have hφp : ∀ p : k[X], φ (algebraMap k[X] (RatFunc k) p) = aeval z p := fun p =>
    RatFunc.liftRingHom_algebraMap _ _ p
  obtain ⟨ord, ho, hext⟩ := exists_isOrder_extend_general φ (isOrder_neg_intDegree k)
  refine ⟨ord, ho, fun c hc => ?_, ?_⟩
  · have hc' : RatFunc.C c ≠ 0 := (_root_.map_ne_zero _).mpr hc
    have e : φ (RatFunc.C c) = algebraMap k K c := by
      rw [← RatFunc.algebraMap_C, hφp, aeval_C]
    rw [← e, hext _ hc', RatFunc.intDegree_C]
    simp
  · have e : φ RatFunc.X = z := by rw [← RatFunc.algebraMap_X, hφp, aeval_X]
    rw [← e, hext _ RatFunc.X_ne_zero, RatFunc.intDegree_X]
    simp

namespace IsOrder

variable {ord : K → ℚ}

/-- A finite sum of elements of order `≥ q` has order `≥ q`. -/
theorem ge_sum (ho : IsOrder ord) {ι : Type*} (s : Finset ι) (f : ι → K) {q : ℚ}
    (hf : ∀ i ∈ s, OrdGe ord (f i) q) : OrdGe ord (∑ i ∈ s, f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact OrdGe.zero q
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ho.ge_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {k : Type*} [Field k] [Algebra k K]

/-- A polynomial of degree `≤ d` in an element of order `-1` has order `≥ -d`, if the order is
trivial on the coefficients. -/
theorem ge_aeval (ho : IsOrder ord) (hk : ∀ c : k, c ≠ 0 → ord (algebraMap k K c) = 0)
    {z : K} (hz0 : z ≠ 0) (hz : ord z = -1) {p : k[X]} {d : ℕ} (hd : p.natDegree ≤ d) :
    OrdGe ord (aeval z p) (-(d : ℚ)) := by
  rw [aeval_eq_sum_range]
  refine ho.ge_sum _ _ fun i hi => ?_
  have hi' : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  by_cases hc : p.coeff i = 0
  · rw [hc, zero_smul]
    exact OrdGe.zero _
  · refine Or.inr ?_
    rw [Algebra.smul_def, ho.mul _ _ ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero _ hz0),
      hk _ hc, ho.pow hz0, hz]
    have : (i : ℚ) ≤ d := by exact_mod_cast hi'
    linarith

/-- **The order at infinity on `k[z]`.** If `ord` is trivial on `k` and `ord z = -1`, then a
nonzero polynomial `p` has `p(z) ≠ 0` and `ord p(z) = -deg p`. -/
theorem ord_aeval (ho : IsOrder ord) (hk : ∀ c : k, c ≠ 0 → ord (algebraMap k K c) = 0)
    {z : K} (hz0 : z ≠ 0) (hz : ord z = -1) {p : k[X]} (hp : p ≠ 0) :
    aeval z p ≠ 0 ∧ ord (aeval z p) = -(p.natDegree : ℚ) := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hlead : algebraMap k K p.leadingCoeff * z ^ p.natDegree ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hlc) (pow_ne_zero _ hz0)
  have hord : ord (algebraMap k K p.leadingCoeff * z ^ p.natDegree) = -(p.natDegree : ℚ) := by
    rw [ho.mul _ _ ((_root_.map_ne_zero _).mpr hlc) (pow_ne_zero _ hz0), hk _ hlc, ho.pow hz0, hz]
    ring
  have e : aeval z p = algebraMap k K p.leadingCoeff * z ^ p.natDegree + aeval z p.eraseLead := by
    conv_lhs => rw [← eraseLead_add_monomial_natDegree_leadingCoeff p]
    rw [map_add, aeval_monomial, add_comm]
  rcases Nat.eq_zero_or_pos p.natDegree with hd | hd
  · -- a constant
    have hpe : p.eraseLead = 0 := by
      rw [eq_C_of_natDegree_eq_zero hd]
      exact eraseLead_C _
    rw [e, hpe, map_zero, add_zero]
    exact ⟨hlead, hord⟩
  · have hge := ho.ge_aeval hk hz0 hz (p := p.eraseLead) (d := p.natDegree - 1)
      (eraseLead_natDegree_le p)
    have hlt : -(p.natDegree : ℚ) < -((p.natDegree - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hd]
      push_cast
      linarith
    rw [e]
    exact ho.add_exact hlead hord hge hlt

end IsOrder

end QS.MomentField
