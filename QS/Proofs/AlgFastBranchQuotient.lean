module

public import QS.Proofs.AlgFastBranchMSpecial

/-! Quotient tests for the signed chart. Keep the receiving ring
abstract when evaluating polynomials in the eight generators. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem by_quotient {I : Ideal A} {x : A}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (q : A →ₐ[ℂ] B),
      (∀ z, q z = 0 ↔ z ∈ I) → q x = 0) : x ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem.mp
    (h (A ⧸ I) (Ideal.Quotient.mkₐ ℂ I) (fun _ => Ideal.Quotient.eq_zero_iff_mem))

def pushDerivation {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (I : Ideal A) (h : ∀ z ∈ I, D z ∈ I) : Derivation ℂ (A ⧸ I) (A ⧸ I) :=
  let π := Ideal.Quotient.mkₐ ℂ I
  Derivation.mk' ((I.restrictScalars ℂ).liftQ (π.toLinearMap.comp D.toLinearMap)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (h x hx))) (by
      intro x y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I x
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
      rw [← map_mul]
      change π (D (a*b)) = π a * π (D b) + π b * π (D a)
      rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul])

theorem differential_quotient {R : Type} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ A A) (I : Ideal A) (h : ∀ z ∈ I, D z ∈ I)
    (π : A →ₐ[ℂ] R) (hp : I ≤ RingHom.ker π) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (q : A →ₐ[ℂ] B)
      (δ : Derivation ℂ B B) (φ : B →+* R),
      (∀ z, δ (q z) = q (D z)) ∧ (∀ z ∈ I, q z = 0) ∧ ∀ z, φ (q z) = π z :=
  ⟨A ⧸ I,inferInstance,inferInstance,Ideal.Quotient.mkₐ ℂ I,pushDerivation D I h,
    Ideal.Quotient.lift I π.toRingHom (fun _ hz => hp hz),fun _ => rfl,
    fun _ hz => Ideal.Quotient.eq_zero_iff_mem.mpr hz,fun _ => rfl⟩

end

end QS.ParticularAlg.Fast.Branch.Signed
