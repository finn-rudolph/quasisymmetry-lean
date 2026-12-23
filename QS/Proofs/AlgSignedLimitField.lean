module

public import QS.Proofs.AlgSignedLimitCore
public import QS.Lib.ParticularAlgVertical
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Ring

/-! An algebraic specialization of the normalized tilt gives a field.
Only the algebraic coefficient field embeds. The original germ field
need not embed in the residue field. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open Polynomial

variable {k : Germ} {A : Subalgebra ℂ Germ} {V : ValuationSubring Germ}
  {D : Germ → Germ} {R : Type} [CommRing R] [Algebra ℂ R] {q : Collapse A V D R}

def castBase (q : Collapse A V D R) (ha : ∀ a ∈ alg k, a ∈ A) : alg k →+* R :=
  q.proj.toRingHom.comp
    { toFun := fun a => ⟨a.val,ha _ a.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem cast_image (q : Collapse A V D R) (ha : ∀ a ∈ alg k, a ∈ A)
    {z : Germ} (hz : z ∈ alg k) : Image q z (castBase q ha ⟨z,hz⟩) :=
  ⟨ha z hz,rfl⟩

theorem cast_aeval (ha : ∀ a ∈ alg k, a ∈ A) {u : Germ} {U : R}
    (hu : Image q u U) (P : (alg k)[X]) :
    Image q (aeval u P) (eval₂ (castBase q ha) U P) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,eval₂_C]
    exact cast_image q ha a.property
  | add p r hp hr => rw [map_add,eval₂_add]; exact hp.add hr
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,eval₂_mul,eval₂_X]
    exact ih.mul hu

theorem cast_algebraic (ha : ∀ a ∈ alg k, a ∈ A) {c u : Germ} {U : R}
    (hc : Image q c 0) (hn : c ≠ 0)
    (hu : Image q u U) (h : IsAlgebraic (IntermediateField.adjoin (alg k) {c}) u) :
    letI := (castBase q ha).toAlgebra
    IsAlgebraic (alg k) U := by
  obtain ⟨P,hP,t,mt,he⟩ := specialize (A := A.toSubring) (fun b => ha _ b.property)
    hc.mem hu.mem hn h
  let := (castBase q ha).toAlgebra
  refine ⟨P,hP,?_⟩
  rw [aeval_def]
  exact ((cast_aeval ha hu P).transfer (hc.mul (q.read mt)) he).trans (zero_mul _)

theorem cast_field [IsDomain R] (q : Collapse A V D R) (hπ : Function.Surjective q.proj)
    (ha : ∀ a ∈ alg k, a ∈ A)
    (hh : letI := (castBase q ha).toAlgebra
          ∀ (a : Germ) (ma : a ∈ A), IsAlgebraic (alg k) (q.proj ⟨a,ma⟩)) : IsField R := by
  let := (castBase q ha).toAlgebra
  let : Algebra.IsIntegral (alg k) R := ⟨fun r => by
    obtain ⟨x,rfl⟩ := hπ r
    exact (hh x x.property).isIntegral⟩
  exact isField_of_isIntegral_of_isField' (Field.toIsField (alg k))


end

end QS.ParticularAlg.ConicEnd
