module

public import QS.Lib.ActiveClockFieldOrder
public import QS.Lib.MomentFieldPuiseuxBound
public import QS.Lib.MomentFieldPuiseuxCore
import QS.Lib.MomentFieldValuationBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact leading action of the Euler derivative above infinity.

A unit g cannot have Euler derivative of order zero. Otherwise repeated
differentiation would make the order trivial on k(g), hence also on z
by exchange. Applying this observation to a denominator-cleared unit
gives the rational coefficient in the leading derivative. -/

@[expose] public section

namespace QS.ActiveClock.LogOrder

open MomentField MomentField.Puiseux Polynomial IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {k F : IntermediateField ℝ K} {z g a : K} {o : K → ℚ} {d : K → K}

structure AtInfinity (k : IntermediateField ℝ K) (z : K) (o : K → ℚ) : Prop where
  order : IsOrder o
  base : ∀ c ∈ k, c ≠ 0 → o c = 0
  pole : o z = -1
  ne : z ≠ 0

noncomputable def Extension (k : IntermediateField ℝ K) (z : K) :=
  IntermediateField.adjoin ℝ (insert z (k : Set K))

omit [CharZero K] in
theorem base_le : k ≤ Extension k z := (Set.subset_insert _ _).trans (subset_adjoin _ _)

omit [CharZero K] in
theorem variable_mem : z ∈ Extension k z := subset_adjoin _ _ (Set.mem_insert _ _)

structure Euler (k F : IntermediateField ℝ K) (o : K → ℚ) (d : K → K) : Prop where
  le : k ≤ F
  deriv : IsDerivOn F d
  zero : ∀ a ∈ k, d a = 0
  bound : ∀ a ∈ F, a ≠ 0 → OrdGe o (d a) (o a)

omit [CharZero K] in
theorem Euler.into (h : Euler k F o d) : IsDerivInto F d :=
  ⟨h.deriv.add, h.deriv.mul, h.deriv.const⟩

omit [CharZero K] in
theorem Euler.strict (h : Euler k F o d) {t : ℚ} (ha : a ∈ F) (ht : Higher o a t) :
    Higher o (d a) t := by
  by_cases hn : a = 0
  · exact Or.inl (by rw [hn, h.deriv.zero])
  exact Higher.of_ge (h.bound _ ha hn) (ht.resolve_left hn)

namespace AtInfinity

variable (p : AtInfinity k z o)
include p

omit [CharZero K] in
theorem trans : Transcendental k z := by
  intro ha
  have hh := p.order.ord_eq_zero_of_isAlgebraic_of_mem p.base p.ne ha
  linarith [p.pole]

omit [CharZero K] in
theorem eval_bound (hg : OrdGe o g 0) (q : k[X]) : OrdGe o (aeval g q) 0 := by
  induction q using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add]; exact p.order.ge_add h₁ h₂
  | monomial n c =>
    rw [aeval_monomial, IntermediateField.algebraMap_apply]
    have hc : OrdGe o (c : K) 0 := or_iff_not_imp_left.mpr fun h => (p.base _ c.2 h).ge
    simpa using p.order.ge_mul hc (p.order.ge_pow hg n)

theorem eval_high (h : Euler k F o d) (hg : g ∈ F) (hn : d g ≠ 0)
    (hd : o (d g) = 0) (q : k[X]) (hq : Higher o (aeval g q) 0) : q = 0 := by
  have aux (n : ℕ) : ∀ r : k[X], r.natDegree ≤ n → Higher o (aeval g r) 0 → r = 0 := by
    induction n with
    | zero =>
      intro r hr hh
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hr)] at hh ⊢
      rw [aeval_C, IntermediateField.algebraMap_apply] at hh
      by_cases hz : (r.coeff 0 : K) = 0
      · rw [show r.coeff 0 = 0 from Subtype.ext hz, map_zero]
      exact False.elim ((p.base _ (r.coeff 0).2 hz).not_gt (hh.resolve_left hz))
    | succ n ih =>
      intro r hr hh
      have hd' : derivative r = 0 := by
        by_cases hr' : r.natDegree = 0
        · rw [eq_C_of_natDegree_eq_zero hr', derivative_C]
        have hh' := h.strict (IsDerivInto.aeval_mem h.le hg r) hh
        rw [h.into.aeval_of_const h.le h.zero hg, mul_comm] at hh'
        exact ih _ (by have := natDegree_derivative_lt hr'; omega)
          (Higher.cancel p.order hn hd hh')
      apply ih r _ hh
      rw [eq_C_of_derivative_eq_zero hd', natDegree_C]; omega
  exact aux _ _ le_rfl hq

theorem euler_unit (h : Euler k F o d) (hg : g ∈ F)
    (halg : IsAlgebraic (Extension k z) g) (hg₀ : OrdGe o g 0) : Higher o (d g) 0 := by
  by_contra hn
  obtain ⟨hd, hlt⟩ := not_or.mp hn
  have hne : g ≠ 0 := fun h₀ => hd (by rw [h₀, h.deriv.zero])
  have he : o (d g) = 0 :=
    le_antisymm (le_of_not_gt hlt) ((hg₀.resolve_left hne).trans ((h.bound _ hg hne).resolve_left hd))
  have hall (q : k[X]) (hq : aeval g q ≠ 0) : o (aeval g q) = 0 := by
    refine le_antisymm (le_of_not_gt ?_) ((p.eval_bound hg₀ q).resolve_left hq)
    intro hl
    have h₀ := p.eval_high h hg hd he q (Or.inr hl)
    exact hq (by rw [h₀, map_zero])
  have hm : ∀ c ∈ Extension k g, c ≠ 0 → o c = 0 := by
    intro c hc hc₀
    obtain ⟨u, v, hv, rfl⟩ := exists_rep_of_mem_adjoin_insert hc
    have hu : aeval g u ≠ 0 := fun h => hc₀ (by rw [h, zero_div])
    rw [p.order.div hu hv, hall u hu, hall v hv, sub_self]
  have htrans : g ∉ acl (k : Set K) := by
    intro h'
    exact hd (h.into.eq_zero_of_isAlgebraic h.le h.zero hg
      (mem_algClosure.mp (mem_acl_coe_iff.mp h')))
  have hz : IsAlgebraic (Extension k g) z :=
    (mem_acl _ _).mp (acl_exchange ((mem_acl _ _).mpr halg) htrans)
  have hh := p.order.ord_eq_zero_of_isAlgebraic_of_mem hm p.ne hz
  linarith [p.pole]

end AtInfinity

end QS.ActiveClock.LogOrder
