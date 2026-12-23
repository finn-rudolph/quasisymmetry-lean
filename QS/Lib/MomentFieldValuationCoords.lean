module

public import QS.Lib.MomentFieldOrder
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Algebraic.Defs
import QS.Lib.MomentFieldValuationPole
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FinCases

/-!
# The order part of Newton–Puiseux at infinity

* `transcendental_adjoin_I`: if `s, t, z` are algebraically independent over `ℝ` and `i² = -1`,
  then `z` is transcendental over `ℝ(i, s, t)` (independence persists over the algebraic
  extension `ℝ(i)`, `AlgebraicIndependent.extendScalars`).
* `exists_order_pole_of_algebraicIndependent`: hence an order of `K` trivial on `ℝ(i, s, t)` with
  `ord z = -1`: the first three conclusions of `exists_puiseux_order` (`MomentFieldPuiseux`).
-/

public section

namespace QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- If `s, t, z` are algebraically independent over `ℝ` and `i² = -1`, then `z` is transcendental
over `ℝ(i, s, t)`. -/
theorem transcendental_adjoin_I {I s t z : K} (hI : I ^ 2 = -1)
    (hind : AlgebraicIndependent ℝ ![s, t, z]) :
    Transcendental (IntermediateField.adjoin ℝ ({I, s, t} : Set K)) z := by
  set C := IntermediateField.adjoin ℝ ({I} : Set K)
  have hIint : IsIntegral ℝ I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_add_C 1 two_ne_zero
    · simp [hI]
  have hindC : AlgebraicIndependent C ![s, t, z] :=
    hind.extendScalars C (alg := IntermediateField.isAlgebraic_adjoin_simple hIint)
  have h1 := hindC.transcendental_adjoin (s := ({0, 1} : Set (Fin 3))) (i := 2) (by decide)
  have himg : (![s, t, z] '' ({0, 1} : Set (Fin 3))) = {s, t} := by
    simp [Set.image_insert_eq]
  rw [himg] at h1
  have h2 : Transcendental (IntermediateField.adjoin C ({s, t} : Set K)) z :=
    IntermediateField.transcendental_adjoin_iff.mpr h1
  have hle : IntermediateField.adjoin ℝ ({I, s, t} : Set K) ≤
      (IntermediateField.adjoin C ({s, t} : Set K)).restrictScalars ℝ := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact (IntermediateField.adjoin C ({s, t} : Set K)).algebraMap_mem
        ⟨y, IntermediateField.subset_adjoin ℝ _ rfl⟩
    · exact IntermediateField.subset_adjoin C _ (Or.inl rfl)
    · exact IntermediateField.subset_adjoin C _ (Or.inr rfl)
  let f : IntermediateField.adjoin ℝ ({I, s, t} : Set K) →+*
      IntermediateField.adjoin C ({s, t} : Set K) :=
    { toFun := fun x => ⟨x, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  exact h2.of_ringHom_of_comp_eq f (RingHom.id K) hf (RingHom.ext fun _ => rfl)

/-- **The order part of `exists_puiseux_order`.** If `s, t, z` are algebraically independent over
`ℝ` and `i² = -1`, some order of `K` is trivial on `ℝ(i, s, t)` and has `ord z = -1`. -/
theorem exists_order_pole_of_algebraicIndependent {I s t z : K} (hI : I ^ 2 = -1)
    (hind : AlgebraicIndependent ℝ ![s, t, z]) :
    ∃ ord : K → ℚ, IsOrder ord ∧
      (∀ c ∈ IntermediateField.adjoin ℝ ({I, s, t} : Set K), c ≠ 0 → ord c = 0) ∧
      ord z = -1 := by
  obtain ⟨ord, ho, hk, hz⟩ := exists_isOrder_pole (transcendental_adjoin_I hI hind)
  refine ⟨ord, ho, fun c hc hc0 => ?_, hz⟩
  have h := hk ⟨c, hc⟩ fun h0 => hc0 (congrArg Subtype.val h0)
  rwa [IntermediateField.algebraMap_apply] at h

end QS.MomentField
