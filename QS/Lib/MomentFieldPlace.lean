module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldDeriv
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Algebraic.Integral
import QS.Lib.MomentFieldValuationPole

/-!
# Places at infinity and constants

* `exists_order_pole`: an element `z` transcendental over an intermediate field `k` has a
  pole for some `ℚ`-valued order of the ambient field that is trivial on `k` (from
  `exists_isOrder_pole` in `MomentFieldValuationPole`).
* `IsComplexConstants.deriv_eq_zero_of_isAlgebraic`: an element algebraic over `ℝ(i)` is a
  constant (`D z = 0`), by differentiating its minimal polynomial (separable, characteristic
  zero).
* `IsComplexConstants.deriv_eq_zero_of_ordGe`: if `z` has no pole for any order trivial on
  `ℝ(i)`, then `D z = 0` (the compactness argument).
-/

@[expose] public section

namespace QS.MomentField

open Polynomial

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- **A pole at infinity.** If `z` is transcendental over an intermediate field `k`, some order
`ord : K → ℚ` of a valuation of `K` is trivial on `k` and has `ord z = -1`: the degree valuation
of `k(z)` at `z = ∞`, extended to `K` (Gauss extension over a transcendence basis of `K/k(z)`,
then an algebraic extension, Chevalley; the value group stays in `ℚ`, the divisible hull of
`ℤ`). `CharZero K` is not used.

Proved by `exists_isOrder_pole` (`MomentFieldValuationPole`), through the general
extension `exists_isOrder_extend_general` (`MomentFieldValuationGeneral`). -/
theorem exists_order_pole [CharZero K] {k : IntermediateField ℝ K} {z : K}
    (hz : Transcendental k z) :
    ∃ ord : K → ℚ, IsOrder ord ∧ (∀ c ∈ k, c ≠ 0 → ord c = 0) ∧ ord z = -1 := by
  obtain ⟨ord, ho, hk, hz1⟩ := exists_isOrder_pole hz
  refine ⟨ord, ho, fun c hc hc0 => ?_, hz1⟩
  have h := hk ⟨c, hc⟩ fun h0 => hc0 (congrArg Subtype.val h0)
  rwa [IntermediateField.algebraMap_apply] at h

variable {D : K → K}

/-- A derivation vanishing on `ℝ` and on a set `S` vanishes on `ℝ(S)`. -/
theorem IsRealDeriv.eq_zero_of_mem_adjoin (hD : IsRealDeriv D) {S : Set K}
    (hS : ∀ s ∈ S, D s = 0) {f : K} (hf : f ∈ IntermediateField.adjoin ℝ S) : D f = 0 := by
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => exact hD.const x
  | add x y _ _ ihx ihy => rw [hD.add, ihx, ihy, add_zero]
  | inv x _ ihx =>
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, hD.zero]
    · rw [hD.inv hx0, ihx, neg_zero, zero_mul]
  | mul x y _ _ ihx ihy => rw [hD.mul, ihx, ihy, zero_mul, mul_zero, add_zero]

/-- The derivative of `p(z)` for `p` with coefficients killed by `D`. -/
theorem IsRealDeriv.aeval_of_const (hD : IsRealDeriv D) {C : IntermediateField ℝ K}
    (hC : ∀ c ∈ C, D c = 0) (p : C[X]) (z : K) :
    D (aeval z p) = aeval z (derivative p) * D z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hD.add, hp, hq, derivative_add, map_add, add_mul]
  | monomial n c =>
    have hc0 : D (algebraMap C K c) = 0 := hC _ c.2
    rw [aeval_monomial, derivative_monomial, aeval_monomial, hD.mul, hc0, zero_mul, zero_add]
    rcases n with _ | n
    · simp [hD.one]
    · rw [hD.pow]
      simp only [map_mul, map_natCast, Nat.add_sub_cancel, IntermediateField.algebraMap_apply]
      push_cast
      ring

/-- An element algebraic over `ℝ(i)` is a constant. -/
theorem IsComplexConstants.deriv_eq_zero_of_isAlgebraic [CharZero K] {I : K}
    (hC : IsComplexConstants D I) {z : K}
    (hz : IsAlgebraic (IntermediateField.adjoin ℝ ({I} : Set K)) z) : D z = 0 := by
  set C := IntermediateField.adjoin ℝ ({I} : Set K)
  have hkill : ∀ c ∈ C, D c = 0 := fun c hc =>
    hC.deriv.eq_zero_of_mem_adjoin
      (fun s hs => by rw [Set.mem_singleton_iff.mp hs]; exact hC.deriv_I) hc
  have hint := hz.isIntegral
  have hsep : (minpoly C z).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have e := hC.deriv.aeval_of_const hkill (minpoly C z) z
  rw [minpoly.aeval, hC.deriv.zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval C z))

/-- **No poles, constant.** If `z` has no pole for any order of `K` trivial on `ℝ(i)`, then
`D z = 0`. -/
theorem IsComplexConstants.deriv_eq_zero_of_ordGe [CharZero K] {I : K}
    (hC : IsComplexConstants D I) {z : K}
    (hz : ∀ ord : K → ℚ, IsOrder ord →
      (∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0) → OrdGe ord z 0) :
    D z = 0 := by
  by_contra hD
  obtain ⟨ord, ho, hk, hz1⟩ := exists_order_pole (k := IntermediateField.adjoin ℝ ({I} : Set K))
    (z := z) fun halg => hD (hC.deriv_eq_zero_of_isAlgebraic halg)
  rcases hz ord ho hk with h0 | h0
  · exact hD (by rw [h0, hC.deriv.zero])
  · rw [hz1] at h0
    norm_num at h0

/-- If `D` maps a generating set `S` into `L ⊇ ℝ(S)`, it maps `ℝ(S)` into `L`. -/
theorem IsRealDeriv.deriv_mem_of_adjoin_le (hD : IsRealDeriv D) {S : Set K}
    {L : IntermediateField ℝ K} (hSL : IntermediateField.adjoin ℝ S ≤ L) (hS : ∀ s ∈ S, D s ∈ L)
    {f : K} (hf : f ∈ IntermediateField.adjoin ℝ S) : D f ∈ L := by
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => rw [hD.const]; exact zero_mem L
  | add x y _ _ ihx ihy => rw [hD.add]; exact add_mem ihx ihy
  | inv x hx ihx =>
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, hD.zero]
      exact zero_mem L
    · rw [hD.inv hx0]
      exact mul_mem (neg_mem ihx) (pow_mem (inv_mem (hSL hx)) 2)
  | mul x y hx hy ihx ihy =>
    rw [hD.mul]
    exact add_mem (mul_mem ihx (hSL hy)) (mul_mem (hSL hx) ihy)

end QS.MomentField
