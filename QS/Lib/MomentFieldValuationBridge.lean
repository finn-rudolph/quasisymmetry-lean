module

public import QS.Lib.MomentFieldOrder
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.Tactic.Linarith

/-!
# Orders as Mathlib valuations; orders on algebraic elements

* `IsOrder.toValuation`: an order `ord` is the valuation `x ↦ ofAdd (-ord x)`, `0 ↦ 0`, with
  values in `WithZero (Multiplicative ℚ)`; Mathlib's valuation library applies to orders.
* `IsOrder.exists_nsmul_eq_of_isAlgebraic`: a nonzero `x` algebraic over `k` has
  `n * ord x = ord c` for some `n ≥ 1` and `c ∈ k`, `c ≠ 0` (two terms of the minimal polynomial
  tie).
* `IsOrder.ord_eq_zero_of_isAlgebraic` (`_of_mem` for an intermediate field): an order trivial on
  `k` is trivial on every nonzero element algebraic over `k` (e.g. trivial on `ℝ(w)` ⇒ trivial
  on `ℂ(w) = ℝ(w)(i)`).
-/

public section

namespace QS.MomentField.IsOrder

variable {K : Type*} [Field K] {ord : K → ℚ}

open Classical in
/-- The Mathlib valuation of an order: `x ↦ ofAdd (-ord x)`, `0 ↦ 0`. -/
noncomputable def toValuation (ho : IsOrder ord) : Valuation K (WithZero (Multiplicative ℚ)) where
  toFun x := if x = 0 then 0 else ((Multiplicative.ofAdd (-ord x) : Multiplicative ℚ) :
    WithZero (Multiplicative ℚ))
  map_zero' := ite_eq_left rfl
  map_one' := by
    rw [ite_eq_right one_ne_zero, ho.one, neg_zero, ofAdd_zero, WithZero.coe_one]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy,
      ho.mul x y hx hy, neg_add, ofAdd_add, WithZero.coe_mul]
  map_add_le_max' x y := by
    by_cases hxy : x + y = 0
    · simp [hxy]
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [ite_eq_right hxy, ite_eq_right hx, ite_eq_right hy]
    have h := ho.add x y hx hy hxy
    rcases le_total (ord x) (ord y) with hle | hle
    · rw [min_eq_left hle] at h
      exact le_max_of_le_left (WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by linarith)))
    · rw [min_eq_right hle] at h
      exact le_max_of_le_right (WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by linarith)))

theorem toValuation_apply (ho : IsOrder ord) {x : K} (hx : x ≠ 0) :
    ho.toValuation x = ((Multiplicative.ofAdd (-ord x) : Multiplicative ℚ) :
      WithZero (Multiplicative ℚ)) :=
  ite_eq_right hx

variable {k : Type*} [Field k] [Algebra k K]

/-- **Tie in a minimal polynomial.** A nonzero `x` algebraic over `k` has a positive multiple of
its order among the orders of nonzero elements of `k`. -/
theorem exists_nsmul_eq_of_isAlgebraic (ho : IsOrder ord) {x : K} (hx : x ≠ 0)
    (halg : IsAlgebraic k x) :
    ∃ (n : ℕ) (c : k), 0 < n ∧ c ≠ 0 ∧ (n : ℚ) * ord x = ord (algebraMap k K c) := by
  obtain ⟨n, c, hn, -, h⟩ := ho.toValuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic halg
  have hc : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, toValuation_apply ho hx] at h
    exact WithZero.coe_ne_zero (pow_eq_zero_iff hn.ne' |>.mp h)
  refine ⟨n, c, hn, hc, ?_⟩
  rw [toValuation_apply ho hx, toValuation_apply ho ((_root_.map_ne_zero _).mpr hc),
    ← WithZero.coe_pow, WithZero.coe_inj, ← ofAdd_nsmul, Multiplicative.ofAdd.injective.eq_iff,
    nsmul_eq_mul] at h
  linarith

/-- **Orders trivial on `k` are trivial on its algebraic elements.** -/
theorem ord_eq_zero_of_isAlgebraic (ho : IsOrder ord)
    (hk : ∀ c : k, c ≠ 0 → ord (algebraMap k K c) = 0) {x : K} (hx : x ≠ 0)
    (halg : IsAlgebraic k x) : ord x = 0 := by
  obtain ⟨n, c, hn, hc, h⟩ := ho.exists_nsmul_eq_of_isAlgebraic hx halg
  rw [hk c hc] at h
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  exact (mul_eq_zero.mp h).resolve_left hn'

/-- `ord_eq_zero_of_isAlgebraic` for an intermediate field `k`, in the form of
`exists_order_pole`: trivial on `k` ⇒ trivial on the nonzero elements algebraic over `k`. -/
theorem ord_eq_zero_of_isAlgebraic_of_mem {E : Type*} [Field E] [Algebra E K]
    {k : IntermediateField E K} (ho : IsOrder ord) (hk : ∀ c ∈ k, c ≠ 0 → ord c = 0) {x : K}
    (hx : x ≠ 0) (halg : IsAlgebraic k x) : ord x = 0 :=
  ho.ord_eq_zero_of_isAlgebraic (k := k)
    (fun c hc => hk c c.2 fun h => hc (Subtype.ext h)) hx halg

end QS.MomentField.IsOrder
