module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import QS.Lib.PlanePeriods

/-! # A compact orbit of the line is a circle (step C6.3)

Let `γ` be a continuous nonconstant map of the real line, open onto its
compact image, such that `γ u = γ v` implies that `u - v` is a period. Then
the image is homeomorphic to a circle: the periods form a discrete
nonzero subgroup.
-/

open Set Filter Topology

namespace QS

/-- A nonconstant continuous orbit, open onto its compact range, with
returns independent of the starting time, is parametrized by a circle. -/
public theorem circle_of_compact_orbit {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ : ℝ → X} (hc : Continuous γ) (hk : IsCompact (range γ))
    (ho : ∀ u, ∀ U ∈ 𝓝 u, γ '' U ∈ 𝓝[range γ] (γ u))
    (hn : ¬ ∀ u, γ u = γ 0)
    (hret : ∀ u v, γ u = γ v → Function.Periodic γ (u - v)) :
    Nonempty (Circle ≃ₜ range γ) := by
  let L : AddSubgroup ℝ := {
    carrier := {t | Function.Periodic γ t}
    zero_mem' := Function.periodic_with_period_zero γ
    add_mem' := fun h k => Function.Periodic.add_period h k
    neg_mem' := fun h => Function.Periodic.neg h }
  have nd : ¬ Dense (L : Set ℝ) := by
    intro hd
    apply hn
    have hsub : (L : Set ℝ) ⊆ {t | γ t = γ 0} := fun t ht =>
      (show Function.Periodic γ t from ht).eq
    exact fun u => closure_minimal hsub (isClosed_eq hc continuous_const) (hd u)
  obtain ⟨T, hT⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq L).mp
    (L.dense_or_isCyclic.resolve_left nd)
  have gen (u v) (he : γ u = γ v) : u - v ∈ AddSubgroup.zmultiples T := by
    rw [hT]
    exact hret u v he
  have ht : T ≠ 0 := by
    intro h
    have hs := QS.Analytic.span_periods hk rfl ho (⊥ : Submodule ℤ ℝ)
      (fun u v he => by simpa [h] using gen u v he)
    simp at hs
  have hp : Function.Periodic γ T := show T ∈ L from hT ▸ AddSubgroup.mem_zmultiples T
  have hl : Continuous hp.lift :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples T)).continuous_iff.mpr hc
  have hi : Function.Injective hp.lift := by
    intro u v
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact fun h => QuotientAddGroup.eq_iff_sub_mem.mpr (gen x y h)
  let e := (AddCircle.homeomorphCircle ht).symm
  have hr : range (hp.lift ∘ e) = range γ := by
    rw [e.surjective.range_comp]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective u
      exact ⟨y, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(u : AddCircle T), rfl⟩
  rw [← hr]
  exact ⟨((hl.comp e.continuous).isClosedEmbedding (hi.comp e.injective)).isEmbedding.toHomeomorph⟩

end QS
