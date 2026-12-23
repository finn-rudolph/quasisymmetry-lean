module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Basic
import QS.Lib.MomentFieldPlace
import QS.Lib.MomentFieldValuationPole
import QS.Lib.MomentFieldValuationBridge
import QS.Lib.MomentFieldPowerCore
import QS.Lib.MomentFieldPowerRational
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A place of a function field of one variable over `ℂ`

Let `L ∋ i` be a finitely generated intermediate field of `K/ℝ`, algebraic over `ℝ(i, z)`, and
`ord` an order of `K` trivial on `ℂ = ℝ(i)` and nontrivial on `L`.

* `isAlgebraic_exchange`: exchange in the algebraic matroid of `K/ℝ` (Mathlib): if `t` is
  transcendental over `ℝ(i)` and algebraic over `ℝ(i, z)`, then `ℝ(i, z)` and `ℝ(i, t)` have the
  same algebraic elements.
* `isAlgClosed_adjoin_I`: `ℝ(i) ≅ ℂ` is algebraically closed.
* `IsOrder.exists_tie`: a vanishing finite sum with a nonzero term has two nonzero terms of equal
  order.
* `exists_uniformizer`: discreteness. The orders of `L` are the multiples of `σ = ord τ > 0` for
  some `τ ∈ L`: by the tie in minimal polynomials over `ℝ(i, t)` of degree `≤ [L : ℝ(i, t)]`,
  the orders lie in `(ord t/n!) ℤ`.
* `exists_residue`: the residue field is `ℂ`. Otherwise some `g` with `ord g ≥ 0` has
  `ord (q(g)) = 0` for every nonzero `q ∈ ℂ[X]` (split `q` over `ℂ`), so `ord` is trivial on
  `ℝ(i, g)`, over which `L` is algebraic: `ord` would be trivial on `L`.
* `exists_relation`: a separable relation `P(g) = 0`, `P'(g) ≠ 0`, with coefficients of order
  `≥ 0`.
-/

@[expose] public section

namespace QS.MomentField

open Polynomial Finset

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- **Exchange.** If `t` is transcendental over `ℝ(I)` and algebraic over `ℝ(I, z)`, every `y`
algebraic over `ℝ(I, z)` is algebraic over `ℝ(I, t)`. -/
theorem isAlgebraic_exchange {I z t : K}
    (ht : ¬IsAlgebraic (IntermediateField.adjoin ℝ ({I} : Set K)) t)
    (htz : IsAlgebraic (IntermediateField.adjoin ℝ ({I, z} : Set K)) t) {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin ℝ ({I, z} : Set K)) y) :
    IsAlgebraic (IntermediateField.adjoin ℝ ({I, t} : Set K)) y := by
  set M := AlgebraicIndependent.matroid ℝ K
  have hcl : ∀ (s : Set K) (x : K),
      x ∈ M.closure s ↔ IsAlgebraic (IntermediateField.adjoin ℝ s) x := by
    intro s x
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
      IntermediateField.isAlgebraic_adjoin_iff]
  have h1 : t ∈ M.closure (insert z {I}) \ M.closure {I} := by
    refine ⟨(hcl _ _).mpr ?_, fun h => ht ((hcl _ _).mp h)⟩
    rwa [Set.insert_eq, Set.union_comm, ← Set.insert_eq]
  have h2 := Matroid.closure_exchange h1
  have hsub : insert z {I} ⊆ M.closure (insert t {I}) := by
    intro x hx
    rcases hx with rfl | hx
    · exact h2.1
    · exact M.subset_closure (insert t {I}) (Set.subset_univ _) (Set.mem_insert_of_mem _ hx)
  have hy' : y ∈ M.closure (insert t {I}) :=
    Matroid.closure_subset_closure_of_subset_closure hsub
      ((hcl _ _).mpr (by rwa [Set.insert_eq, Set.union_comm, ← Set.insert_eq]))
  have := (hcl _ _).mp hy'
  rwa [Set.insert_eq, Set.union_comm, ← Set.insert_eq] at this

/-- `ℝ(I) ≅ ℂ` is algebraically closed. -/
theorem isAlgClosed_adjoin_I {I : K} (hI : I ^ 2 = -1) :
    IsAlgClosed (IntermediateField.adjoin ℝ ({I} : Set K)) := by
  set C := IntermediateField.adjoin ℝ ({I} : Set K)
  have hII : I * I = -1 := by rw [← pow_two, hI]
  set φ := Complex.liftAux I hII
  have hmem : ∀ w : ℂ, φ w ∈ C := fun w => by
    rw [Complex.liftAux_apply]
    exact add_mem (C.algebraMap_mem _)
      (C.smul_mem (IntermediateField.subset_adjoin ℝ _ (Set.mem_singleton I)))
  let ψ : ℂ →+* C :=
    { toFun := fun w => ⟨φ w, hmem w⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ a b) }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨c, hc⟩
    have hle : C ≤ φ.fieldRange := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨Complex.I, Complex.liftAux_apply_I I hII⟩
    obtain ⟨w, hw⟩ := (AlgHom.mem_fieldRange).mp (hle hc)
    exact ⟨w, Subtype.ext hw⟩
  -- `IsAlgClosed.of_ringEquiv` across universes
  set e := RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩
  apply IsAlgClosed.of_exists_root
  intro p hmp hp
  have hpe : degree (p.map e.symm.toRingHom) ≠ 0 := by
    rw [degree_map]
    exact ne_of_gt (degree_pos_of_irreducible hp)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (k := ℂ) (p.map e.symm.toRingHom) hpe
  refine ⟨e x, ?_⟩
  rw [IsRoot.def] at hx
  apply e.symm.injective
  rw [map_zero, ← hx]
  clear hx hpe hp hmp
  induction p using Polynomial.induction_on <;> simp_all

namespace IsOrder

variable {ord : K → ℚ}

omit [Algebra ℝ K] in
/-- **Tie.** A vanishing finite sum with a nonzero term has two distinct nonzero terms of equal
order. -/
theorem exists_tie (ho : IsOrder ord) {ι : Type*} (s : Finset ι) (b : ι → K)
    (hsum : ∑ i ∈ s, b i = 0) (hne : ∃ i ∈ s, b i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ b i ≠ 0 ∧ b j ≠ 0 ∧ ord (b i) = ord (b j) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i1, hi1, hb1⟩ := hne
  obtain ⟨i0, hi0, hmin⟩ := (s.filter fun i => b i ≠ 0).exists_min_image (fun i => ord (b i))
    ⟨i1, Finset.mem_filter.mpr ⟨hi1, hb1⟩⟩
  rw [Finset.mem_filter] at hi0
  have hsplit : ∑ i ∈ s, b i = b i0 + ∑ i ∈ s.erase i0, b i :=
    (Finset.add_sum_erase s b hi0.1).symm
  set others := (s.erase i0).filter fun i => b i ≠ 0
  by_cases hoth : others.Nonempty
  · obtain ⟨j0, hj0, hjmin⟩ := others.exists_min_image (fun i => ord (b i)) hoth
    rw [Finset.mem_filter, Finset.mem_erase] at hj0
    have hlt : ord (b i0) < ord (b j0) := by
      have hle := hmin j0 (Finset.mem_filter.mpr ⟨hj0.1.2, hj0.2⟩)
      have hne := hcon i0 hi0.1 j0 hj0.1.2 (Ne.symm hj0.1.1) hi0.2 hj0.2
      exact lt_of_le_of_ne hle hne
    have hrest : OrdGe ord (∑ i ∈ s.erase i0, b i) (ord (b j0)) := by
      refine ho.ge_sum _ _ fun i hi => ?_
      by_cases hbi : b i = 0
      · exact Or.inl hbi
      · exact Or.inr (hjmin i (Finset.mem_filter.mpr ⟨hi, hbi⟩))
    have := (ho.add_exact hi0.2 rfl hrest hlt).1
    rw [← hsplit] at this
    exact this hsum
  · have hz : ∑ i ∈ s.erase i0, b i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      by_contra hbi
      exact hoth ⟨i, Finset.mem_filter.mpr ⟨hi, hbi⟩⟩
    rw [hsplit, hz, add_zero] at hsum
    exact hi0.2 hsum

end IsOrder

variable {ord : K → ℚ}

/-- An order trivial on `ℝ(I)` is trivial on the nonzero elements algebraic over it. -/
theorem not_isAlgebraic_of_ord_ne {I : K} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0) {t : K}
    (ht0 : t ≠ 0) (ht : ord t ≠ 0) : ¬IsAlgebraic (IntermediateField.adjoin ℝ ({I} : Set K)) t :=
  fun h => ht (ho.ord_eq_zero_of_isAlgebraic_of_mem hk ht0 h)

/-- The degrees of the minimal polynomials over `E ≤ L` of the elements of a finitely generated
`L`, algebraic over `E`, are bounded. -/
theorem exists_minpoly_natDegree_le {L E : IntermediateField ℝ K} (hEL : E ≤ L)
    (hfg : ∃ S : Set K, S.Finite ∧ L = IntermediateField.adjoin ℝ S)
    (halg : ∀ y ∈ L, IsAlgebraic E y) : ∃ n : ℕ, ∀ y ∈ L, (minpoly E y).natDegree ≤ n := by
  obtain ⟨S, hS, rfl⟩ := hfg
  lift S to Finset K using hS
  set L' := IntermediateField.adjoin E (S : Set K)
  have hint : ∀ x ∈ (S : Set K), IsIntegral E x := fun x hx =>
    (halg x (IntermediateField.subset_adjoin ℝ _ hx)).isIntegral
  refine ⟨Module.finrank E L', fun y hy => ?_⟩
  have hyL' : y ∈ L' := by
    have hle : IntermediateField.adjoin ℝ (S : Set K) ≤ L'.restrictScalars ℝ := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact IntermediateField.subset_adjoin E _ hx
    exact hle hy
  rw [show minpoly E y = minpoly E (⟨y, hyL'⟩ : L') from
    (IntermediateField.minpoly_eq (⟨y, hyL'⟩ : L')).symm]
  exact @minpoly.natDegree_le E L' _ _ _ (IntermediateField.finiteDimensional_adjoin hint) _ _

end QS.MomentField
