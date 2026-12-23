module

public import QS.Lib.IndependentClockExpansionResidue
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-! Extend a specified order, including the induced map on the original
residue field. Apply this across the first normalizing root. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open ActiveClock ActiveClock.LogOrder MomentField IntermediateField IsLocalRing

noncomputable section

variable {K L : Type} [Field K] [Field L] {o : K → ℚ}

theorem injective {R : Type} [CommRing R] [IsDomain R]
    (v : IsOrder o) (t : Disk v) (ht : (t:K) ≠ 0) (ho : o t = 1)
    (φ : Disk v →+* R) (hne : φ t ≠ 0) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  by_contra hn
  have hn' : (x:K) ≠ 0 := fun h => hn (Subtype.ext h)
  obtain ⟨n,h⟩ := exists_nat_gt (o x)
  have he : OrdGe o ((t:K)^n/x) 0 :=
    .inr (by rw [v.div (pow_ne_zero _ ht) hn',v.pow ht,ho,mul_one]; exact sub_nonneg.mpr h.le)
  let a : Disk v := ⟨_,v.mem_valuationSubring.mpr he⟩
  have ha : a*x = t^n := Subtype.ext (div_mul_cancel₀ _ hn')
  exact pow_ne_zero n hne (by rw [← map_pow,← ha,map_mul,hx,mul_zero])

variable [Algebra ℝ K] [Algebra ℝ L] {F : IntermediateField ℝ K} {z : K}

theorem finite_extension (i : K →ₐ[ℝ] L) (hi : i.toRingHom.Finite)
    [FiniteDimensional (Extension F z) K] :
    FiniteDimensional (Extension (F.map i) (i z)) L := by
  let G := Extension (F.map i) (i z)
  have h : (Extension F z).map i = G := by
    rw [Extension,adjoin_map,Set.image_insert_eq,← IntermediateField.coe_map]
    rfl
  let f : Extension F z →+* G := (i.toRingHom.comp (Extension F z).val.toRingHom).codRestrict
    G.toSubring (fun x => show i x ∈ G from h ▸ (mem_map _).mpr ⟨x,x.2,rfl⟩)
  apply RingHom.finite_algebraMap.mp
  apply RingHom.Finite.of_comp_finite (f := f)
  exact hi.comp (RingHom.finite_algebraMap.mpr (inferInstanceAs
    (Module.Finite (Extension F z) K)))

theorem prolong (p : AtInfinity F z o) (i : K →ₐ[ℝ] L) (hi : i.toRingHom.Finite) :
    ∃ w : L → ℚ, AtInfinity (F.map i) (i z) w ∧ ∀ x, x ≠ 0 → w (i x) = o x := by
  obtain ⟨w,hw,he⟩ := exists_isOrder_extend i.toRingHom p.order (by
    let := i.toRingHom.toAlgebra
    let : Module.Finite K L := hi
    intro x
    obtain ⟨q,hq,hx⟩ := IsAlgebraic.of_finite K x
    exact ⟨q,hq,by rwa [Polynomial.aeval_def] at hx⟩)
  refine ⟨w,⟨hw,?_,(he _ p.ne).trans p.pole,(map_ne_zero i).mpr p.ne⟩,he⟩
  intro y hy hn
  obtain ⟨x,hx,rfl⟩ := (mem_map _).mp hy
  have hx' := (map_ne_zero i).mp hn
  exact (he _ hx').trans (p.base _ hx hx')

end
end QS.ClockExclusion.Expansion
