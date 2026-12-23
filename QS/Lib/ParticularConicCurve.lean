module

public import QS.Defs.CurvaturePlaces
public import QS.Lib.MomentFieldDeriv
import QS.Lib.MomentFieldPlace
import QS.Proofs.MomentFieldChain
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! Regard the complex Taylor field of `ParticularAlgebraicity` and `ParticularPlaces` as a real
field with i adjoined. Use the two constant-series maps explicitly to avoid relying on
equality of the algebra structures through ℂ and through power series. -/

@[expose] public section

namespace QS.ParticularConic

open MomentField
open scoped LaurentSeries

noncomputable section

abbrev ii : ℂ⸨X⸩ := HahnSeries.C Complex.I

abbrev D : ℂ⸨X⸩ → ℂ⸨X⸩ := LaurentSeries.derivative ℂ

theorem constants : IsComplexConstants D ii := PeriodicMoment.laurent_isComplexConstants

theorem complexC (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  rfl

theorem complexIn {L : IntermediateField ℝ ℂ⸨X⸩} (hi : ii ∈ L) (c : ℂ) :
    algebraMap ℂ ℂ⸨X⸩ c ∈ L := by
  have h := add_mem (L.algebraMap_mem c.re) (mul_mem (L.algebraMap_mem c.im) hi)
  unfold ii at h
  rw [PeriodicMoment.laurent_algebraMap_real, PeriodicMoment.laurent_algebraMap_real,
    ← map_mul, ← map_add, Complex.re_add_im] at h
  rwa [complexC]

private theorem complexToReal {S : Set ℂ⸨X⸩} {f : ℂ⸨X⸩}
    (h : f ∈ IntermediateField.adjoin ℂ S) :
    f ∈ IntermediateField.adjoin ℝ (insert ii S) := by
  induction h using IntermediateField.adjoin_induction with
  | mem x hx => exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hx)
  | algebraMap c => exact complexIn (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) c
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hx hy => exact mul_mem hx hy
  | inv _ _ hx => exact inv_mem hx

private theorem realToComplex {S : Set ℂ⸨X⸩} {f : ℂ⸨X⸩}
    (h : f ∈ IntermediateField.adjoin ℝ (insert ii S)) :
    f ∈ IntermediateField.adjoin ℂ S := by
  induction h using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · rw [show ii = algebraMap ℂ ℂ⸨X⸩ Complex.I from (complexC _).symm]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin _ _ hx
  | algebraMap c =>
    rw [PeriodicMoment.laurent_algebraMap_real, ← complexC]
    exact IntermediateField.algebraMap_mem _ _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hx hy => exact mul_mem hx hy
  | inv _ _ hx => exact inv_mem hx

private theorem scalarChange {S : Set ℂ⸨X⸩} {f : ℂ⸨X⸩}
    (h : IsAlgebraic (IntermediateField.adjoin ℂ S) f) :
    IsAlgebraic (IntermediateField.adjoin ℝ (insert ii S)) f := by
  let A := IntermediateField.adjoin ℂ S
  let B := IntermediateField.adjoin ℝ (insert ii S)
  let j : A →+* B :=
    { toFun := fun a => ⟨a.val, complexToReal a.property⟩
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hp, hq⟩ := h
  refine ⟨p.map j, (Polynomial.map_ne_zero_iff j.injective).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hq

/-- One generated, algebraic curve. The derivation acts in the ambient Laurent field. -/
structure Curve {F : IntermediateField ℂ ℂ⸨X⸩} (k : F) : Prop where
  moving : D (F.val k) ≠ 0
  generated : ∃ L : IntermediateField ℝ ℂ⸨X⸩,
    (∀ f, f ∈ L ↔ f ∈ F) ∧ ii ∈ L ∧
    (∃ S : Set ℂ⸨X⸩, S.Finite ∧ L = IntermediateField.adjoin ℝ S) ∧
    ∀ f ∈ L, IsAlgebraic (IntermediateField.adjoin ℝ {ii, F.val k}) f

theorem curveOfLower {d : PressureData} {s : ℝ} (ha : d.LowerAlgebraicAt s)
    (hk : D ((d.germField s).val (d.coord s 0)) ≠ 0) : Curve (d.coord s 0) := by
  let S := Set.range (d.lowerGerm s)
  refine ⟨hk, IntermediateField.adjoin ℝ (insert ii S),
    fun f => ⟨realToComplex, complexToReal⟩, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _),
    ⟨_, (Set.finite_range _).insert _, rfl⟩, ?_⟩
  intro f hf
  apply scalarChange
  have h := realToComplex hf
  clear hf
  induction h using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ha i
  | algebraMap c => exact (isAlgebraic_algebraMap c).tower_top _
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy
  | inv _ _ hx => exact hx.inv

end

end QS.ParticularConic
