module

public import Mathlib.RingTheory.Localization.FractionRing
public import QS.Lib.ParticularAlgConstants
public import QS.Proofs.AlgFastBranchDimension
public import QS.Proofs.AlgFastBranchRise
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.Ring

/-! A proper section of a surface carries at most one independent
function. The argument applies to any prime on that section. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

open AlgebraicIndependent

variable {A K : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Field K] [Algebra ℂ K]

theorem closure_field {S : Set K} {x : K} :
    x ∈ (matroid ℂ K).closure S ↔ IsAlgebraic (IntermediateField.adjoin ℂ S) x := by
  rw [matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Subalgebra.mem_algebraicClosure _ _

theorem one_of_simple {u : K}
    (h : ∀ y : K, IsAlgebraic (IntermediateField.adjoin ℂ {u}) y) : DegreeOne K := by
  intro x hx y
  have he : x ∉ (matroid ℂ K).closure ∅ := by
    intro he
    rw [matroid_closure_eq,Algebra.adjoin_empty,SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure] at he
    exact hx (Subalgebra.isAlgebraic_of_isAlgebraic_bot he)
  have hu : u ∈ (matroid ℂ K).closure {x} := by
    have h₁ := Matroid.mem_closure_insert (f := u) he
    rw [show insert u (∅ : Set K) = {u} by ext; simp,
      show insert x (∅ : Set K) = {x} by ext; simp] at h₁
    exact h₁ (closure_field.mpr (h x))
  apply closure_field.mp
  have hsub : ({u} : Set K) ⊆ (matroid ℂ K).closure {x} := Set.singleton_subset_iff.mpr hu
  exact Matroid.closure_subset_closure_of_subset_closure hsub (closure_field.mpr (h y))

theorem Two.fiber (h : Two A) (σ : A →ₐ[ℂ] K)
    {c : A} (hc : c ≠ 0) (he : σ c = 0) (u : Fin 2 → A)
    (hu : AlgebraicIndependent ℂ (σ ∘ u)) : False := by
  have hu' : AlgebraicIndependent ℂ u := hu.of_comp σ
  let B := Algebra.adjoin ℂ (Set.range u)
  have inj (x : B) (hx : σ x.val = 0) : x = 0 := by
    have hh : MvPolynomial.aeval (σ ∘ u) = σ.comp (MvPolynomial.aeval u) := by ext; simp
    have ht : hu'.repr x = 0 := by
      apply (algebraicIndependent_iff_injective_aeval.mp hu)
      rw [hh,AlgHom.comp_apply,hu'.aeval_repr,hx,map_zero]
    exact Subtype.ext (by rw [← hu'.aeval_repr x,ht,map_zero]; rfl)
  have ht : Transcendental B c := by
    intro ha
    obtain ⟨q,hq,hz⟩ := ha.exists_coeff_ne_zero_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hc)
    have hp := congrArg σ hz
    nth_rw 1 [← Polynomial.X_mul_divX_add q] at hp
    rw [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,map_add,map_mul,he,zero_mul,
      zero_add,map_zero σ] at hp
    exact hq (inj _ hp)
  have hi := (hu'.option_iff_transcendental c).mpr ht
  have h₃ := hi.comp (finSuccEquiv' (0 : Fin 3)) (finSuccEquiv' _).injective
  exact (by decide : ¬ 3 ≤ 2) (h 3 _ (algebraicIndependent_iff_injective_aeval.mp h₃))

theorem Two.image (h : Two A) (σ : A →ₐ[ℂ] K)
    {c t : A} (hc : c ≠ 0) (he : σ c = 0) (ht : Transcendental ℂ (σ t))
    (f : ∀ z : K, ∃ a b : A, σ a / σ b = z) : DegreeOne K := by
  have hi (a : A) : IsAlgebraic (IntermediateField.adjoin ℂ {σ t}) (σ a) := by
    by_contra hn
    let u := fun _ : Fin 1 => σ t
    have hu : AlgebraicIndependent ℂ u := algebraicIndependent_unique_type_iff.mpr ht
    have ho := (hu.option_iff_transcendental (σ a)).mpr (by
      have hr : Set.range u = {σ t} := Set.range_const
      rw [hr,← IntermediateField.transcendental_adjoin_iff]
      exact hn)
    let e := finSuccEquiv' (0 : Fin 2)
    let v : Fin 2 → A := fun i => (e i).elim a (fun _ => t)
    apply h.fiber σ hc he v
    have hv : σ ∘ v = (fun o : Option (Fin 1) => o.elim (σ a) u) ∘ e := by
      funext i
      simp only [Function.comp_apply,v]
      cases e i <;> rfl
    rw [hv]
    exact ho.comp _ e.injective
  apply one_of_simple (u := σ t)
  intro y
  obtain ⟨a,b,rfl⟩ := f y
  exact mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr (hi a))
    (mem_algebraicClosure_iff.mpr (hi b)))

end

end QS.ParticularAlg.Fast.Branch

/-! Generic point of a differential curve. We extend by the quotient
rule on all fractions here, as opposed to the equal-weight fractions
in the fast frame. -/

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]

theorem subprime (D : Derivation ℂ A A) {I Q : Ideal A}
    (hs : ∀ a ∈ I, D a ∈ I) (hQ : Q.IsPrime) (hle : I ≤ Q) :
    ∃ P : Ideal A, P.IsPrime ∧ I ≤ P ∧ P ≤ Q ∧ ∀ x ∈ P, D x ∈ P := by
  let q := Ideal.Quotient.mk I
  have hk : RingHom.ker q = I := Ideal.mk_ker
  have ho : Function.Surjective q := Ideal.Quotient.mk_surjective
  let _ : (Q.map q).IsPrime := Ideal.map_isPrime_of_surjective ho (hk.le.trans hle)
  obtain ⟨L,hL,hLQ⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal (A ⧸ I)) ≤ Q.map q from bot_le)
  let _ := hL.isPrime
  refine ⟨L.comap q,Ideal.comap_isPrime _ _,?_,?_,fun x hx => ?_⟩
  · intro x hx
    change q x ∈ L
    rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  · have he := Ideal.comap_map_of_surjective q ho Q
    change Ideal.comap q (Ideal.map q Q) = Q ⊔ RingHom.ker q at he
    rw [hk,sup_eq_left.mpr hle] at he
    exact (Ideal.comap_mono hLQ).trans he.le
  exact stable_prime hL (quotientD D I hs) (show q x ∈ L from hx)

structure Generic (D : Derivation ℂ A A) (K : Type) [Field K] [Algebra ℂ K] where
  σ : A →ₐ[ℂ] K
  stable : ∀ a, σ a = 0 → σ (D a) = 0
  dense : ∀ z : K, ∃ a b : A, σ b ≠ 0 ∧ σ a / σ b = z

namespace Generic

variable {D : Derivation ℂ A A} (b : Generic D K) {x y u v : K}

def Slope (x u : K) : Prop :=
  ∃ a c : A, b.σ c ≠ 0 ∧ b.σ a = x * b.σ c ∧
    b.σ (D a) = u * b.σ c + x * b.σ (D c)

theorem prod (a c : A) : b.σ (D (a*c)) = b.σ a*b.σ (D c) + b.σ c*b.σ (D a) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem slope_exists (x : K) : ∃ u, b.Slope x u := by
  obtain ⟨a,c,hc,hx⟩ := b.dense x
  refine ⟨(b.σ (D a)-x*b.σ (D c))/b.σ c,a,c,hc,(div_eq_iff hc).mp hx,?_⟩
  rw [div_mul_cancel₀ _ hc,sub_add_cancel]

variable {b}

theorem Slope.unique (h : b.Slope x u) (h' : b.Slope x v) : u = v := by
  obtain ⟨a,c,hc,ha,hu⟩ := h
  obtain ⟨d,e,he,hd,hv⟩ := h'
  have hs := b.stable (a*e-c*d) (by rw [map_sub,map_mul,map_mul,ha,hd]; ring)
  rw [map_sub,map_sub,b.prod,b.prod,ha,hd,hu,hv] at hs
  apply mul_right_cancel₀ (mul_ne_zero hc he)
  apply sub_eq_zero.mp
  convert hs using 1
  ring

theorem Slope.add (h : b.Slope x u) (h' : b.Slope y v) : b.Slope (x+y) (u+v) := by
  obtain ⟨a,c,hc,ha,hu⟩ := h
  obtain ⟨d,e,he,hd,hv⟩ := h'
  refine ⟨a*e+c*d,c*e,by rw [map_mul]; exact mul_ne_zero hc he,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hd]
    ring
  rw [map_add,map_add,b.prod,b.prod,b.prod,map_mul,ha,hd,hu,hv]
  ring

theorem Slope.mul (h : b.Slope x u) (h' : b.Slope y v) :
    b.Slope (x*y) (x*v+y*u) := by
  obtain ⟨a,c,hc,ha,hu⟩ := h
  obtain ⟨d,e,he,hd,hv⟩ := h'
  refine ⟨a*d,c*e,by rw [map_mul]; exact mul_ne_zero hc he,?_,?_⟩
  · rw [map_mul,map_mul,ha,hd,mul_mul_mul_comm]
  rw [b.prod,b.prod,map_mul,ha,hd,hu,hv]
  ring

theorem Slope.smul (h : b.Slope x u) (k : ℂ) : b.Slope (k • x) (k • u) := by
  obtain ⟨a,c,hc,ha,hu⟩ := h
  refine ⟨k • a,c,hc,?_,?_⟩
  · rw [map_smul,ha,smul_mul_assoc]
  rw [Derivation.map_smul,map_smul,hu,smul_add,smul_mul_assoc,smul_mul_assoc]

variable (b)


def fieldD : Derivation ℂ K K :=
  Derivation.mk' {
    toFun x := (b.slope_exists x).choose
    map_add' := fun x y => (b.slope_exists (x+y)).choose_spec.unique
      ((b.slope_exists x).choose_spec.add (b.slope_exists y).choose_spec)
    map_smul' := fun k x => (b.slope_exists (k • x)).choose_spec.unique
      ((b.slope_exists x).choose_spec.smul k)
  } (fun x y => (b.slope_exists (x*y)).choose_spec.unique
      ((b.slope_exists x).choose_spec.mul (b.slope_exists y).choose_spec))

theorem deriv (x : A) : b.fieldD (b.σ x) = b.σ (D x) := by
  apply (b.slope_exists _).choose_spec.unique
  exact ⟨x,1,by simp,by simp,by simp⟩

theorem degree [IsDomain A] (h : Two A) {c t : A}
    (hc : c ≠ 0) (he : b.σ c = 0) (ht : Transcendental ℂ (b.σ t)) : DegreeOne K := by
  apply h.image b.σ hc he ht
  intro z
  obtain ⟨a,c,_,hz⟩ := b.dense z
  exact ⟨a,c,hz⟩

theorem exists_of_prime {P : Ideal A} (hp : P.IsPrime) (hs : ∀ a ∈ P, D a ∈ P) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (g : Generic D K), ∀ a, g.σ a = 0 ↔ a ∈ P := by
  let K := FractionRing (A ⧸ P)
  let σ : A →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ (A ⧸ P) K).comp (Ideal.Quotient.mkₐ ℂ P)
  have hk (a : A) : σ a = 0 ↔ a ∈ P := by
    change algebraMap (A ⧸ P) K (Ideal.Quotient.mk P a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ K),Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨K,inferInstance,inferInstance,
    ⟨σ,fun a ha => (hk _).mpr (hs _ ((hk _).mp ha)),?_⟩,hk⟩
  intro z
  obtain ⟨a,c,hc,he⟩ := IsFractionRing.div_surjective (A ⧸ P) z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P a
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P c
  exact ⟨a,c,IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := A ⧸ P) (K := K) hc,he⟩

end Generic

end

end QS.ParticularAlg.Fast.Branch
