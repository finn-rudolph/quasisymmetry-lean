module

public import QS.Lib.ActiveClockFieldDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental

/-! Transcendence degree and finite differential extensions inside one
ambient field. The ordinary base need not be a differential field. -/

public section

namespace QS.IndependentClock

open IntermediateField ActiveClock

variable {F K : Type} [Field F] [Field K] [Algebra F K] {S T : Set K}
  {A E : IntermediateField F K} {x : K}

/-- Passing to a finite extension inside K preserves ordinary transcendence degree. -/
theorem trdeg_finite (h : A ≤ E) (hf : FiniteDimensional A (extendScalars h)) :
    Algebra.trdeg F E = Algebra.trdeg F A := by
  have hz : Algebra.trdeg A (extendScalars h) = 0 := trdeg_eq_zero
  have he := trdeg_add_eq F A (A := (extendScalars h : IntermediateField A K))
  rw [hz, add_zero] at he
  exact he.symm

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_one (ht : Transcendental F x) :
    Algebra.trdeg F (adjoin F {x}) = 1 := by
  have hz : Algebra.trdeg (Algebra.adjoin F {x}) (adjoin F {x}) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq F (Algebra.adjoin F {x}), hz, add_zero,
    ← (Polynomial.algEquivOfTranscendental F x ht).trdeg_eq, Polynomial.trdeg_of_isDomain]

theorem trdeg_insert (ht : Transcendental (adjoin F S) x) :
    Algebra.trdeg F (adjoin F (insert x S)) = Algebra.trdeg F (adjoin F S) + 1 := by
  have he := trdeg_add_eq F (adjoin F S) (A := adjoin (adjoin F S) {x})
  rw [trdeg_one ht] at he
  rw [← Set.singleton_union, Set.union_comm, ← adjoin_adjoin_left]
  exact he.symm

/-- The adjoin of finitely many algebraic generators is finite over any
intermediate field contained in it over which they are algebraic. -/
theorem finite_adjoin [Finite S] (ha : A ≤ adjoin F S)
    (halg : ∀ y ∈ S, IsAlgebraic A y) : FiniteDimensional A (extendScalars ha) := by
  rw [extendScalars_adjoin]
  exact finiteDimensional_adjoin fun y hy => (halg y hy).isIntegral

/-- If the derivatives of finitely many generators are algebraic over the
generated field, adjoining these first derivatives suffices for all orders.
The coefficient field F consists of constants. -/
theorem finite_differential_adjoin [CharZero F] {D : K → K}
    (hd : IsDerivative D) (hc : ∀ c : F, D (algebraMap F K c) = 0)
    (hD : ∀ y ∈ S, IsAlgebraic (adjoin F S) (D y)) :
    let E' := adjoin F (S ∪ D '' S)
    (∀ y ∈ E', D y ∈ E') ∧ (∀ y ∈ E', IsAlgebraic (adjoin F S) y) := by
  let M := adjoin F S
  let L := adjoin F (S ∪ D '' S)
  have hle : M ≤ L := adjoin.mono F _ _ Set.subset_union_left
  have hderiv : ∀ y ∈ M, D y ∈ L := by
    apply hd.adjoin_mem hle
    · intro c
      rw [hc]
      exact L.zero_mem
    · intro y hy
      exact subset_adjoin F _ (.inr ⟨y, hy, rfl⟩)
  have halg : ∀ y ∈ L, IsAlgebraic M y := by
    apply algebraic_adjoin_le
    rintro _ (hy | ⟨y, hy, rfl⟩)
    · exact algebraic_of_mem (subset_adjoin F _ hy)
    · exact hD y hy
  exact ⟨fun _ hy => hd.algebraic_mem hle hderiv hy (halg _ hy), halg⟩

end QS.IndependentClock
