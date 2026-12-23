module

public import QS.Lib.ParticularAlgFiber
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Specialization of a dependent variable at a nonunit. Work with
a polynomial algebra, so no regularity of a valuation ring under
the derivation has to be assumed. -/

@[expose] public section

namespace QS.ParticularAlg.EndPoint

open Polynomial

noncomputable section

section

variable {B E : Type} [Field B] [Field E] [Algebra B E] {c z : E}

theorem exchange (hz : Transcendental B z) (h : IsAlgebraic (IntermediateField.adjoin B {c}) z) :
    IsAlgebraic (Algebra.adjoin B {z}) c := by
  by_contra ht
  let f : Bool → E := fun b => if b then z else c
  have hi : AlgebraicIndepOn B f {true} :=
    (algebraicIndependent_singleton_iff (⟨true,rfl⟩ : ({true} : Set Bool))).mpr hz
  have ha : AlgebraicIndepOn B f (insert false {true}) := by
    apply hi.insert
    rw [Set.image_singleton]
    exact ht
  have he : insert false ({true} : Set Bool) = insert true {false} := by
    ext b
    cases b <;> simp
  rw [he] at ha
  have hh := ((AlgebraicIndepOn.insert_iff (by decide : true ∉ ({false} : Set Bool))).mp ha).2
  rw [Set.image_singleton] at hh
  exact hh (IntermediateField.isAlgebraic_adjoin_iff.mp h)

theorem specialize {A : Subring E} (ha : ∀ b : B, algebraMap B E b ∈ A)
    (hc : c ∈ A) (hz : z ∈ A) (hn : c ≠ 0)
    (h : IsAlgebraic (IntermediateField.adjoin B {c}) z) :
    ∃ P : B[X], P ≠ 0 ∧ ∃ a ∈ A, aeval z P = c*a := by
  by_cases h₀ : IsAlgebraic B z
  · obtain ⟨p,hp,he⟩ := h₀
    exact ⟨p,hp,0,zero_mem _,by rw [he,mul_zero]⟩
  obtain ⟨t,ht,y,hy,he⟩ := (exchange h₀ h).exists_ne_zero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero hn)
  have h₁ (b : E) (hb : b ∈ Algebra.adjoin B {z}) : b ∈ A := by
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact (show x = z from hx).symm ▸ hz
    | algebraMap b => exact ha b
    | add _ _ _ _ h k => exact add_mem h k
    | mul _ _ _ _ h k => exact mul_mem h k
  have ht' : t ∈ A := by
    clear he
    induction ht using Algebra.adjoin_induction with
    | mem x hx => exact (show x = c from hx).symm ▸ hc
    | algebraMap b => exact h₁ b b.property
    | add _ _ _ _ h k => exact add_mem h k
    | mul _ _ _ _ h k => exact mul_mem h k
  have h₂ (b : E) (hb : b ∈ Algebra.adjoin B {z}) : ∃ p : B[X], aeval z p = b := by
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact ⟨X, by rw [aeval_X, show x = z from hx]⟩
    | algebraMap b => exact ⟨C b, aeval_C _ _⟩
    | add _ _ _ _ h k =>
      obtain ⟨p,rfl⟩ := h
      obtain ⟨q,rfl⟩ := k
      exact ⟨p+q, map_add _ _ _⟩
    | mul _ _ _ _ h k =>
      obtain ⟨p,rfl⟩ := h
      obtain ⟨q,rfl⟩ := k
      exact ⟨p*q, map_mul _ _ _⟩
  obtain ⟨p,hp⟩ := h₂ y y.property
  refine ⟨p, ?_, t, ht', hp.trans he.symm⟩
  intro h
  rw [h,map_zero] at hp
  exact hy (Subtype.ext hp.symm)

end

variable {k p T x j : Germ}

theorem polar_alg (hx : Transcendental (alg k) x)
    (ha : IsAlgebraic (fiberBase k x p) x) (hg : Tilt.norm p T ∈ alg k)
    (hj : j ∈ alg k) :
    IsAlgebraic (IntermediateField.adjoin (alg k) {x⁻¹}) (p+j*T) := by
  let K := IntermediateField.adjoin (alg k) {x⁻¹}
  have ht : IsAlgebraic (IntermediateField.adjoin (alg k) {x}) (p/x^3) :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr (exchange hx ha)
  have he : IntermediateField.adjoin (alg k) {x} = K := by
    apply le_antisymm
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      simpa only [inv_inv] using inv_mem
        (show x⁻¹ ∈ K from IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
    · exact IntermediateField.adjoin_simple_le_iff.mpr
        (inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
  rw [he] at ht
  have hu (a : Germ) (h : a ∈ K) : IsAlgebraic K a :=
    isAlgebraic_algebraMap (⟨a,h⟩ : K)
  have hi : x ∈ K := by rw [← he]; exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hp : IsAlgebraic K p := by
    simpa only [div_mul_cancel₀ _ (pow_ne_zero 3 hx.ne_zero)] using ht.mul (hu _ (pow_mem hi 3))
  have hn := hu _ (K.algebraMap_mem (⟨_,hg⟩ : alg k))
  change IsAlgebraic K (p^2+T^2) at hn
  have hT : IsAlgebraic K T := IsAlgebraic.of_pow (by decide : 0 < 2)
    (by simpa using hn.sub (hp.pow 2))
  exact hp.add ((hu _ (K.algebraMap_mem (⟨_,hj⟩ : alg k))).mul hT)

end

end QS.ParticularAlg.EndPoint
