module

public import QS.Proofs.MixedArcReduction
public import QS.Lib.MomentFieldPuiseuxPlace
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The simultaneous pole uses coordinates L = w/G, N = G/m², m. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

open QS.MomentField.Puiseux

variable {I w G m x y f iw : K} {D : K → K} {c : Profile}

theorem outside {a b : K} {S : Set K} (ha : a ∉ acl S)
    (hb : b ∉ acl (insert a S)) : a ∉ acl (insert b S) :=
  fun h => hb (acl_exchange h ha)

private theorem out_div {a b : K} {S : Set K} (ha : a ∉ acl S)
    (hb : b ∈ IntermediateField.adjoin ℝ S) (hb0 : b ≠ 0) : a/b ∉ acl S := by
  intro h
  have h1 := in_closure.mpr ((mem_acl _ _).mp h)
  have hh := mul_mem h1 (le_closure _ hb)
  rw [div_mul_cancel₀ _ hb0] at hh
  exact ha ((mem_acl _ _).mpr (in_closure.mp hh))

theorem acl_ratio {a b : K} {S : Set K} (ha : a ∈ S) (hb : b ∈ S) : a/b ∈ acl S :=
  adjoin_subset_acl S (div_mem (IntermediateField.subset_adjoin ℝ _ ha)
    (IntermediateField.subset_adjoin ℝ _ hb))

structure Triple (I L N z : K) : Prop where
  left : L ∉ acl {N,z,I}
  mid : N ∉ acl {z,L,I}
  right : z ∉ acl {N,L,I}

theorem coordinates (hw : Transcendental (IntermediateField.adjoin ℝ ({I} : Set K)) w)
    (hg : Transcendental (coeff I w) G) (hm : Transcendental (base I w G) m) :
    Triple I (w/G) (G/m^2) m := by
  have hG0 := hg.ne_zero
  have hm0 := hm.ne_zero
  have hw' : w ∉ acl {I} := fun h => hw ((mem_acl _ _).mp h)
  have hg' : G ∉ acl {w,I} := by
    rw [Set.pair_comm]
    exact fun h => hg ((mem_acl _ _).mp h)
  have hm' : m ∉ acl {I,w,G} := fun h => hm ((mem_acl _ _).mp h)
  have hL := out_div (outside hw' hg') (IntermediateField.subset_adjoin ℝ _ (by simp)) hG0
  have hgI : G ∉ acl {I} := fun h => hg' (acl_mono (by simp) h)
  have hgL : G ∉ acl {w/G,I} := outside hgI hL
  have hmg : m ∉ acl {G,w/G,I} := by
    intro h
    apply hm'
    refine acl_subset_of_subset ?_ h
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with h1|h1|h1 <;> rw [h1]
    · exact subset_acl _ (by simp)
    · exact acl_ratio (by simp) (by simp)
    · exact subset_acl _ (by simp)
  have hgM : G ∉ acl {m,w/G,I} := outside hgL hmg
  have hN := out_div hgM (pow_mem (IntermediateField.subset_adjoin ℝ _ (by simp)) 2)
    (pow_ne_zero _ hm0)
  have hmL : m ∉ acl {w/G,I} := fun h => hmg (acl_mono (by simp) h)
  have hLI : w/G ∉ acl {I} := fun h => hL (acl_mono (by simp) h)
  have hN' : G/m^2 ∉ acl {w/G,m,I} := by rw [Set.insert_comm]; exact hN
  exact ⟨outside (outside hLI hmL) hN',hN,outside hmL hN⟩

theorem Triple.indep {L N : K} (h : Triple I L N m) :
    AlgebraicIndependent ℝ ![L,N,m] := by
  apply algebraicIndependent_of_finite_type' (algebraMap ℝ K).injective
  intro t _ _ i hi
  apply IntermediateField.transcendental_adjoin_iff.mp
  intro halg
  have hc := (mem_acl _ _).mpr halg
  have hsub : ![L,N,m] '' t ⊆ ![L,N,m] '' ({i}ᶜ : Set (Fin 3)) :=
    Set.image_mono (fun j hj e => hi ((Set.mem_singleton_iff.mp e) ▸ hj))
  have hmem := acl_mono hsub hc
  fin_cases i
  · erw [show ({(0:Fin 3)}ᶜ : Set (Fin 3)) = {1,2} by ext j; fin_cases j <;> decide] at hmem
    simp only [Set.image_insert_eq,Set.image_singleton] at hmem
    apply h.left
    exact acl_mono (s := {N,m}) (t := {N,m,I}) (by intro a ha; simp at ha ⊢; tauto) hmem
  · erw [show ({(1:Fin 3)}ᶜ : Set (Fin 3)) = {0,2} by ext j; fin_cases j <;> decide] at hmem
    simp only [Set.image_insert_eq,Set.image_singleton] at hmem
    apply h.mid
    exact acl_mono (s := {L,m}) (t := {m,L,I}) (by intro a ha; simp at ha ⊢; tauto) hmem
  · erw [show ({(2:Fin 3)}ᶜ : Set (Fin 3)) = {0,1} by ext j; fin_cases j <;> decide] at hmem
    simp only [Set.image_insert_eq,Set.image_singleton] at hmem
    apply h.right
    exact acl_mono (s := {L,N}) (t := {N,L,I}) (by intro a ha; simp at ha ⊢; tauto) hmem

theorem Triple.pole {L N : K} (h : Triple I L N m) :
    Transcendental (base I L N) m := by
  intro halg
  apply h.right
  rw [show ({N,L,I} : Set K) = {I,L,N} by ext; simp; tauto]
  exact (mem_acl _ _).mpr halg

end
end QS.RankMixed.MixedArc
