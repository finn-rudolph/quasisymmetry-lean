module

public import QS.Lib.MomentFieldCoefficientRational
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic functions of one coordinate

Setting as in `MomentFieldCoefficientRational`: `D` a derivation of `F ⊇ ℝ`, `k` killed by `D`,
`D r = 1`. "Algebraic function of `r`" means algebraic over `k(r) = k⟮r⟯`.

* `IsRealDeriv.minpoly_coeff_eq`: if `r f' = α f + c` with `α, c` in a `D`-stable field `M ∋ r`,
  the coefficients `aᵢ` of the minimal polynomial of `f` over `M` satisfy
  `r aᵢ' + α (i - n) aᵢ + c (i + 1) aᵢ₊₁ = 0` (`n` the degree, `aₙ = 1`).
* `IsRealDeriv.const_eq_zero_of_isAlgebraic` (**no algebraic logarithm**): `r f' = c ∈ k` with
  `f` algebraic over `k(r)` forces `c = 0`. Coefficient `n - 1` (minus the trace) is in `k(r)`
  and has `r a' = -n c`.
* `IsRealDeriv.exists_rat_of_isAlgebraic` (**rational exponents**): `r B' = α B`, `B ≠ 0`
  algebraic over `k(r)`, `α ∈ k`, forces `n α ∈ ℤ` for some `n ≥ 1`. Coefficient `0` (± the norm)
  is in `k(r)`, is nonzero and has `r a' = n α a`.
* `isAlgebraic_adjoin_swap`, `isAlgebraic_adjoin_trans`: exchange and transitivity for
  one-variable function fields (used for a change of coordinate).
-/

@[expose] public section

namespace QS.MomentField

open Polynomial

/-- `(X p')ᵢ = i pᵢ`. -/
theorem coeff_X_mul_derivative {R : Type*} [CommRing R] (p : R[X]) (i : ℕ) :
    (X * derivative p).coeff i = p.coeff i * i := by
  rcases i with _ | i
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

variable {F : Type*} [Field F] [Algebra ℝ F] {D : F → F} {k : IntermediateField ℝ F}

/-- **Coefficient equations.** Let `M` be a `D`-stable intermediate field containing `r, α, c`,
and `x` integral over `M` with `r D x = α x + c`. Then the coefficients `aᵢ` of the minimal
polynomial `P` of `x` over `M` (degree `n`) satisfy `r D aᵢ + α (i - n) aᵢ + c (i+1) aᵢ₊₁ = 0`.
Proof: `Q = Σ (r D aᵢ) Xⁱ + (α X + c) P' - α n P` vanishes at `x` (it is `r` times the
derivative of `P(x) = 0`) and has degree `< n`. -/
theorem IsRealDeriv.minpoly_coeff_eq (hD : IsRealDeriv D)
    {M : IntermediateField k F} (hM : ∀ y ∈ M, D y ∈ M) {r α c x : F} (hr : r ∈ M)
    (hα : α ∈ M) (hc : c ∈ M) (hx : IsIntegral M x) (h : r * D x = α * x + c) (i : ℕ) :
    r * D ((minpoly M x).coeff i : F) + α * ((i : F) - (minpoly M x).natDegree) *
      (minpoly M x).coeff i + c * ((i : F) + 1) * (minpoly M x).coeff (i + 1) = 0 := by
  set P := minpoly M x with hP
  set n := P.natDegree with hn
  let δ : M → M := fun y => ⟨r * D y, mul_mem hr (hM _ y.2)⟩
  have hδ : ∀ y, (δ y : F) = r * D y := fun y => rfl
  have hδ0 : δ 0 = 0 := Subtype.ext (by rw [hδ]; simp [hD.zero])
  have hδ1 : δ 1 = 0 := Subtype.ext (by rw [hδ]; simp [hD.one])
  let α' : M := ⟨α, hα⟩
  let c' : M := ⟨c, hc⟩
  set S : M[X] := ∑ i ∈ Finset.range (n + 1), C (δ (P.coeff i)) * X ^ i with hS
  set Q : M[X] := S + (C α' * X + C c') * derivative P - C (α' * n) * P with hQ
  have hSc : ∀ j, S.coeff j = δ (P.coeff j) := by
    intro j
    rw [hS, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hj
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range] at hj; omega), hδ0]
  have hQc : ∀ j, Q.coeff j = δ (P.coeff j) + α' * (P.coeff j * j) +
      c' * (P.coeff (j + 1) * (j + 1)) - α' * n * P.coeff j := by
    intro j
    rw [hQ, coeff_sub, coeff_add, hSc, add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul,
      coeff_C_mul, coeff_X_mul_derivative, coeff_derivative]
    ring
  have hmon : P.Monic := minpoly.monic hx
  have hP0 : P ≠ 0 := minpoly.ne_zero hx
  -- `Q(x) = 0`
  have e := hD.aeval_eq_sum P x
  rw [hP, minpoly.aeval, hD.zero, ← hP,
    sum_over_range _ (fun n => by simp [hD.zero]), ← hn] at e
  have hQx : aeval x Q = 0 := by
    have hSx : aeval x S =
        r * ∑ i ∈ Finset.range (n + 1), D (algebraMap M F (P.coeff i)) * x ^ i := by
      rw [hS, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, aeval_C, map_pow, aeval_X, IntermediateField.algebraMap_apply, hδ,
        IntermediateField.algebraMap_apply]
      ring
    rw [hQ, map_sub, map_add, hSx, map_mul, map_mul, hP, minpoly.aeval, ← hP, mul_zero, sub_zero,
      map_add, map_mul, aeval_C, aeval_C, aeval_X, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply]
    show r * _ + (α * x + c) * _ = 0
    rw [← h]
    linear_combination (-r) * e
  -- `deg Q < n`
  have hdeg : Q.degree < P.degree := by
    rw [degree_eq_natDegree hP0, degree_lt_iff_coeff_zero]
    intro m hm
    rw [hQc, coeff_eq_zero_of_natDegree_lt (by omega : n < m + 1)]
    rcases Nat.eq_or_lt_of_le hm with hm | hm
    · rw [← hm, hmon.coeff_natDegree, hδ1]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt hm, hδ0]
      ring
  have hQ0 : Q = 0 := by
    by_contra hQ0
    exact absurd (minpoly.degree_le_of_ne_zero M x hQ0 hQx) (not_le.mpr hdeg)
  have hi := congrArg (fun t : M => (t : F)) ((hQc i).symm.trans (by rw [hQ0, coeff_zero]))
  have hα' : (α' : F) = α := rfl
  have hc' : (c' : F) = c := rfl
  push_cast at hi
  rw [hδ, hα', hc'] at hi
  linear_combination hi

/-- The field `k(r)` is `D`-stable, contains `r` and `k`. -/
theorem IsRealDeriv.adjoin_data (hD : IsRealDeriv D) (hk : ∀ c ∈ k, D c = 0) {r : F}
    (hr : D r = 1) :
    (∀ y ∈ IntermediateField.adjoin k {r}, D y ∈ IntermediateField.adjoin k {r}) ∧
      r ∈ IntermediateField.adjoin k {r} ∧ ∀ c ∈ k, c ∈ IntermediateField.adjoin k {r} := by
  refine ⟨fun _ hy => hD.deriv_mem_adjoin hk hr hy, IntermediateField.mem_adjoin_simple_self k r,
    fun c hc => ?_⟩
  have := IntermediateField.algebraMap_mem (IntermediateField.adjoin k {r}) (⟨c, hc⟩ : k)
  simpa using this

/-- **No algebraic logarithm.** If `f` is algebraic over `k(r)` and `r f' = c ∈ k`, then
`c = 0` (`log r` is not algebraic). -/
theorem IsRealDeriv.const_eq_zero_of_isAlgebraic [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {f : F}
    (hf : IsAlgebraic (IntermediateField.adjoin k {r}) f) {c : F} (hc : c ∈ k)
    (h : r * D f = c) : c = 0 := by
  obtain ⟨hM, hrM, hkM⟩ := hD.adjoin_data hk hr
  set M := IntermediateField.adjoin k {r}
  have hx := hf.isIntegral
  have hn := minpoly.natDegree_pos hx
  have e := hD.minpoly_coeff_eq hM hrM (zero_mem M) (hkM c hc) hx (by rw [h]; ring)
    ((minpoly M f).natDegree - 1)
  rw [Nat.sub_add_cancel hn, (minpoly.monic hx).coeff_natDegree] at e
  have hcast : (((minpoly M f).natDegree - 1 : ℕ) : F) + 1 = (minpoly M f).natDegree := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  rw [hcast] at e
  set n := (minpoly M f).natDegree
  have hnc : -((n : F) * c) ∈ k := neg_mem (mul_mem (IntermediateField.natCast_mem k n) hc)
  have h0 := hD.eq_zero_of_mul_deriv_eq_const hk hr
    (g := ((minpoly M f).coeff (n - 1) : F)) (SetLike.coe_mem _) (c := ⟨_, hnc⟩)
    (by simp only; push_cast at e ⊢; linear_combination e)
  have h1 : -((n : F) * c) = 0 := congrArg Subtype.val h0
  have hn0 : (n : F) ≠ 0 := by exact_mod_cast hn.ne'
  exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left hn0

/-- **Rational exponents.** If `B ≠ 0` is algebraic over `k(r)` and `r B' = α B` with `α ∈ k`,
then `n α ∈ ℤ` for some `n ≥ 1` (`B` behaves like `r^α`, so `α` is rational). -/
theorem IsRealDeriv.exists_rat_of_isAlgebraic [hK : CharZero F] (hD : IsRealDeriv D)
    (hk : ∀ c ∈ k, D c = 0) {r : F} (hr : D r = 1) {B : F}
    (hB : IsAlgebraic (IntermediateField.adjoin k {r}) B) (hB0 : B ≠ 0) {α : F} (hα : α ∈ k)
    (h : r * D B = α * B) : ∃ (n : ℕ) (m : ℤ), 0 < n ∧ (n : F) * α = m := by
  obtain ⟨hM, hrM, hkM⟩ := hD.adjoin_data hk hr
  set M := IntermediateField.adjoin k {r}
  have hx := hB.isIntegral
  have hn := minpoly.natDegree_pos hx
  have e := hD.minpoly_coeff_eq hM hrM (hkM α hα) (zero_mem M) hx (by rw [h]; ring) 0
  set n := (minpoly M B).natDegree
  have ha0 : ((minpoly M B).coeff 0 : F) ≠ 0 := by
    have := minpoly.coeff_zero_ne_zero hx hB0
    exact_mod_cast this
  have hnα : (n : F) * α ∈ k := mul_mem (IntermediateField.natCast_mem k n) hα
  obtain ⟨m, hm⟩ := hD.exists_int_of_mul_deriv_eq_mul hk hr
    (g := ((minpoly M B).coeff 0 : F)) (SetLike.coe_mem _) ha0 (β := ⟨_, hnα⟩)
    (by simp only; push_cast at e ⊢; linear_combination e)
  exact ⟨n, m, hn, by simpa using congrArg Subtype.val hm⟩

/-- **Exchange.** If `q` is transcendental over `k` and algebraic over `k(r)`, then `r` is
algebraic over `k(q)`. -/
theorem isAlgebraic_adjoin_swap {q r : F} (hq : Transcendental k q)
    (hqr : IsAlgebraic (IntermediateField.adjoin k {r}) q) :
    IsAlgebraic (IntermediateField.adjoin k {q}) r := by
  by_contra hr
  have hr' : Transcendental (Algebra.adjoin k {q}) r :=
    IntermediateField.transcendental_adjoin_iff.mp hr
  have h1 : AlgebraicIndepOn k ![q, r] {0} := by
    unfold AlgebraicIndepOn
    rw [algebraicIndependent_unique_type_iff]
    simpa using hq
  have hm' : Transcendental (Algebra.adjoin k (![q, r] '' {0})) (![q, r] 1) := by
    rw [Set.image_singleton]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hr'
  have h2 := h1.insert hm'
  have e : (insert 1 {0} : Set (Fin 2)) = Set.univ := by
    ext i
    fin_cases i <;> simp
  rw [e] at h2
  have hind := AlgebraicIndepOn.univ.mp h2
  have h3 := hind.transcendental_adjoin (s := ({1} : Set (Fin 2))) (i := 0) (by simp)
  rw [Set.image_singleton] at h3
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h3
  exact (IntermediateField.transcendental_adjoin_iff.mpr h3) hqr

/-- **Transitivity.** If `r` is algebraic over `k(q)` and `H` over `k(r)`, then `H` is
algebraic over `k(q)`. -/
theorem isAlgebraic_adjoin_trans {q r H : F}
    (hr : IsAlgebraic (IntermediateField.adjoin k {q}) r)
    (hH : IsAlgebraic (IntermediateField.adjoin k {r}) H) :
    IsAlgebraic (IntermediateField.adjoin k {q}) H := by
  set N := IntermediateField.adjoin k {q}
  set L := algebraicClosure N F
  have hrL : r ∈ L.restrictScalars k := mem_algebraicClosure_iff.mpr hr
  have hle : IntermediateField.adjoin k {r} ≤ L.restrictScalars k :=
    IntermediateField.adjoin_simple_le_iff.mpr hrL
  have hH' : IsAlgebraic (L.restrictScalars k) H := hH.tower_top_of_subalgebra_le hle
  have hH'' : IsAlgebraic L H := hH'
  exact (isIntegral_trans (R := N) (A := L) H hH''.isIntegral).isAlgebraic

end QS.MomentField
