module

public import QS.Proofs.MixedArcPair
import Mathlib.FieldTheory.RatFunc.Basic
import QS.Lib.MomentFieldValuationGeneral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Transfer an order between two transcendental variables, fixing the whole field of coefficients. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

open Polynomial
open scoped nonZeroDivisors

private theorem model {L : IntermediateField ℝ K} {x : K} (hx : Transcendental L x) :
    ∃ φ : RatFunc L →+* K, φ (algebraMap L[X] (RatFunc L) X) = x ∧
      ∀ a : L, φ (algebraMap L[X] (RatFunc L) (C a)) = (a:K) := by
  let f := (aeval x : L[X] →ₐ[L] K).toRingHom
  have hf : L[X]⁰ ≤ K⁰.comap f := by
    intro q hq
    show f q ∈ K⁰
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hz => hx ⟨q,mem_nonZeroDivisors_iff_ne_zero.mp hq,hz⟩
  refine ⟨RatFunc.liftRingHom f hf,?_,?_⟩
  · rw [RatFunc.liftRingHom_algebraMap]
    exact aeval_X _
  · intro a
    rw [RatFunc.liftRingHom_algebraMap]
    exact aeval_C _ _

theorem transfer {L : IntermediateField ℝ K} {x z I : K} {o : K → ℚ}
    (hi : I ∈ L) (hx : Transcendental L x) (hz : Transcendental L z)
    (ho : IsOrder o) (hu : ∀ a ∈ unitBase I z, a ≠ 0 → o a = 0) :
    ∃ o' : K → ℚ, IsOrder o' ∧ (∀ a ∈ unitBase I x, a ≠ 0 → o' a = 0) ∧
      ∀ a ∈ L, a ≠ 0 → o' a = o a := by
  obtain ⟨φ,hφ,hc⟩ := model hx
  obtain ⟨ψ,hψ,hd⟩ := model hz
  have hh : IsOrder (fun t => o (ψ t)) := by
    constructor
    · intro a b ha hb
      rw [map_mul]
      exact ho.mul _ _ ((map_ne_zero ψ).mpr ha) ((map_ne_zero ψ).mpr hb)
    · intro a b ha hb hab
      rw [map_add]
      exact ho.add _ _ ((map_ne_zero ψ).mpr ha) ((map_ne_zero ψ).mpr hb)
        (by rw [← map_add]; exact (map_ne_zero ψ).mpr hab)
  obtain ⟨o',ho',he⟩ := exists_isOrder_extend_general φ hh
  have lift (a : K) (ha : a ∈ L) : ∃ t, φ t = a ∧ ψ t = a :=
    ⟨_,hc ⟨a,ha⟩,hd ⟨a,ha⟩⟩
  have rep (a : K) (ha : a ∈ unitBase I x) : ∃ t, φ t = a ∧ ψ t ∈ unitBase I z := by
    induction ha using IntermediateField.adjoin_induction with
    | mem a h =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h <;> rw [h]
      · exact ⟨_,hφ,by rw [hψ];exact IntermediateField.subset_adjoin ℝ _ (by simp)⟩
      obtain ⟨t,ht,ht'⟩ := lift _ hi
      exact ⟨t,ht,by rw [ht'];exact IntermediateField.subset_adjoin ℝ _ (by simp)⟩
    | algebraMap c =>
      obtain ⟨t,ht,ht'⟩ := lift _ (L.algebraMap_mem c)
      exact ⟨t,ht,by rw [ht'];exact IntermediateField.algebraMap_mem _ _⟩
    | add a b _ _ ih jh =>
      obtain ⟨u,hu,hu'⟩ := ih
      obtain ⟨v,hv,hv'⟩ := jh
      exact ⟨u+v,by rw [map_add,hu,hv],by rw [map_add];exact add_mem hu' hv'⟩
    | mul a b _ _ ih jh =>
      obtain ⟨u,hu,hu'⟩ := ih
      obtain ⟨v,hv,hv'⟩ := jh
      exact ⟨u*v,by rw [map_mul,hu,hv],by rw [map_mul];exact mul_mem hu' hv'⟩
    | inv a _ ih =>
      obtain ⟨u,hu,hu'⟩ := ih
      exact ⟨u⁻¹,by rw [map_inv₀,hu],by rw [map_inv₀];exact inv_mem hu'⟩
  refine ⟨o',ho',?_,?_⟩
  · intro a ha hn
    obtain ⟨t,rfl,ht⟩ := rep a ha
    have h := (map_ne_zero φ).mp hn
    exact (he t h).trans (hu _ ht ((map_ne_zero ψ).mpr h))
  · intro a ha hn
    obtain ⟨t,rfl,ht⟩ := lift a ha
    exact (he t ((map_ne_zero φ).mp hn)).trans (congrArg o ht)

end
end QS.RankMixed.MixedArc
