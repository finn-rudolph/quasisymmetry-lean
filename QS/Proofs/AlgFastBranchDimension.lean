module

public import QS.Proofs.AlgFastBranchPlane
public import QS.Lib.MomentFieldValuationPole
public import QS.Lib.ParticularAlgDeriv
public import QS.Lib.ParticularAlgResidues
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.NormNum

/-! A generic norm pole and the surface dimension bound in P.
For any one coordinate not algebraic over ℂ(k,G), exchange lets us
take the residue of that coordinate generic too. Thus a principal
classification with even an unspecified complex residue suffices. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open MomentField AlgebraicIndependent Cardinal

noncomputable section

structure Place (k G : Germ) where
  o : Germ → ℚ
  order : IsOrder o
  trivial : ∀ a ∈ base k, a ≠ 0 → o a = 0
  pole : o G = -1

variable {k G x : Germ}

namespace Place

def Small (v : Place k G) (x : Germ) : Prop := x = 0 ∨ 0 < v.o x

def At (v : Place k G) (x : Germ) (c : ℂ) : Prop :=
  v.Small (x - algebraMap ℂ Germ c)

theorem exists_over (hG : G ∉ alg k) : Nonempty (Place k G) := by
  have ht : Transcendental (base k) G := mt mem_algebraicClosure_iff.mpr hG
  obtain ⟨o,ho,hb,hp⟩ := exists_isOrder_pole ht
  exact ⟨o,ho,fun a ha hn => hb ⟨a,ha⟩ (fun e => hn (congrArg Subtype.val e)),hp⟩

end Place

abbrev surfaceField (k G : Germ) := algebraicClosure (IntermediateField.adjoin ℂ {G,k}) Germ

theorem closure_iff {S : Set Germ} :
    x ∈ (matroid ℂ Germ).closure S ↔ IsAlgebraic (IntermediateField.adjoin ℂ S) x := by
  rw [matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Subalgebra.mem_algebraicClosure _ _

theorem of_residues (hG : G ∉ alg k)
    (hx : ∀ v : Place k G, ∃ c : ℂ, v.At x c) : x ∈ surfaceField k G := by
  by_cases he : ∃ c : ℂ, x = algebraMap ℂ Germ c
  · obtain ⟨c,rfl⟩ := he
    exact (surfaceField k G).algebraMap_mem (algebraMap ℂ (IntermediateField.adjoin ℂ {G,k}) c)
  apply mem_algebraicClosure_iff.mpr
  apply closure_iff.mp
  apply Matroid.mem_closure_insert (e := G) (X := {k})
    (show G ∉ (matroid ℂ Germ).closure {k} from
      fun h => hG (mem_algebraicClosure_iff.mpr (closure_iff.mp h)))
  apply closure_iff.mpr
  let B := IntermediateField.adjoin ℂ ({x,k} : Set Germ)
  by_contra ht
  obtain ⟨o,ho,hb,hp⟩ := exists_isOrder_pole (show Transcendental B G from ht)
  have hB (a : Germ) (ha : a ∈ B) (hn : a ≠ 0) : o a = 0 :=
    hb ⟨a,ha⟩ (fun e => hn (congrArg Subtype.val e))
  have hle : base k ≤ B := IntermediateField.adjoin.mono _ _ _
    (Set.subset_insert _ _)
  let v : Place k G := ⟨o,ho,fun a ha => hB a (hle ha),hp⟩
  obtain ⟨c,hc⟩ := hx v
  have heq : x - algebraMap ℂ Germ c = 0 := by
    by_contra hn
    have hh := hB _ (sub_mem (IntermediateField.subset_adjoin ℂ {x,k}
      (Set.mem_insert x _)) (B.algebraMap_mem c)) hn
    exact (ne_of_gt (hc.resolve_left hn)) hh
  exact he ⟨c,sub_eq_zero.mp heq⟩

theorem two_of_surface {A : Subalgebra ℂ Germ}
    (ha : ∀ x ∈ A, x ∈ surfaceField k G) : Two A := by
  intro n f hf
  let u : Fin n → Germ := (A.val.comp f) ∘ MvPolynomial.X
  have hi : AlgebraicIndependent ℂ u :=
    (MvPolynomial.algebraicIndependent_X (Fin n) ℂ).map'
      (show Function.Injective (A.val.comp f) from Subtype.val_injective.comp hf)
  have hs : Set.range u ⊆ (matroid ℂ Germ).closure {G,k} := by
    rintro _ ⟨i,rfl⟩
    exact closure_iff.mpr (mem_algebraicClosure_iff.mp (ha _ (f (MvPolynomial.X i)).property))
  have hind : (matroid ℂ Germ).Indep (Set.range u) := hi.to_subtype_range
  have hc := hind.cardinalMk_le_cRk_of_subset hs
  rw [Matroid.cRk_closure, Cardinal.mk_range_eq u hi.injective] at hc
  have h := hc.trans (((matroid ℂ Germ).cRk_le_cardinalMk _).trans Cardinal.mk_insert_le)
  have hh : (n : Cardinal) ≤ 1+1 := by simpa using h
  norm_num at hh
  exact_mod_cast hh

end

end QS.ParticularAlg.Fast.Branch
