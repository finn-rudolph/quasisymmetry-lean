module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.ReesAlgebra
public import Mathlib.RingTheory.FiniteType
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Finiteness.Ideal

/-! A projective normal direction at a prescribed complex point.
Use the affine cone of the Rees algebra. Nakayama prevents the
positive-degree generators of its fibre from all being nilpotent. -/

@[expose] public section

namespace QS.LargeTilt

open Polynomial

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- We extend each coefficient linearly for convenience. Multiplicativity
is only asserted on the indicated ideal powers. -/
structure Initial (I : Ideal A) (χ : A →ₐ[ℂ] ℂ) where
  q : ℕ → A →ₗ[ℂ] ℂ
  ground : ∀ x, q 0 x = χ x
  mul : ∀ {i j : ℕ} {x y : A}, x ∈ I^i → y ∈ I^j → q (i+j) (x*y) = q i x * q j y
  nonzero : ∃ x ∈ I, q 1 x ≠ 0

namespace Initial

variable {I : Ideal A} {χ : A →ₐ[ℂ] ℂ}

def term (n : ℕ) {x : A} (hx : x ∈ I^n) : reesAlgebra I :=
  ⟨monomial n x,reesAlgebra.monomial_mem.mpr hx⟩

theorem prod {i j : ℕ} {x y : A} (hx : x ∈ I^i) (hy : y ∈ I^j) :
    term (i+j) (show x*y ∈ I^(i+j) by rw [pow_add]; exact Ideal.mul_mem_mul hx hy) =
      term i hx * term j hy :=
  Subtype.ext (monomial_mul_monomial _ _ _ _).symm

/-- The forward implication of the coefficient criterion for the Rees
algebra with a possibly larger ideal of scalars. -/
theorem fibre {m : Ideal A} {f : reesAlgebra I}
    (h : f ∈ m.map (algebraMap A (reesAlgebra I))) (n : ℕ) : f.val.coeff n ∈ m * I^n := by
  rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map] at h
  induction h using Submodule.smul_induction_on' with
  | smul r hr m hm =>
    simpa using Ideal.mul_mem_mul hr ((mem_reesAlgebra_iff I _).mp m.2 n)
  | add x hx y hy memx memy => simpa using add_mem memx memy

theorem powers (J : Ideal (reesAlgebra I))
    (h : ∀ x (hx : x ∈ I^1), term 1 hx ∈ J) (n : ℕ) :
    ∀ x (hx : x ∈ I^n), term n hx ∈ J^n := by
  induction n with
  | zero => intro x hx; rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    suffices ∀ z (hz : z ∈ I^n*I),
        term (n+1) (show z ∈ I^(n+1) by rw [pow_succ]; exact hz) ∈ J^(n+1) from this x hx
    intro z hz
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have hb' : b ∈ I^1 := by rwa [pow_one]
      rw [prod ha hb',pow_succ]
      exact Ideal.mul_mem_mul (ih a ha) (h b hb')
    | add a ha b hb u v =>
      convert add_mem u v using 1
      exact Subtype.ext (map_add (monomial (n+1)) a b)

theorem direction [IsNoetherianRing A] [IsDomain A] {c : A} (hc : c ∈ I) (cn : c ≠ 0)
    (χ : A →ₐ[ℂ] ℂ) : ∃ x, ∃ hx : x ∈ I^1,
      term 1 hx ∉ ((RingHom.ker χ).map (algebraMap A (reesAlgebra I))).radical := by
  let m := RingHom.ker χ
  let J := m.map (algebraMap A (reesAlgebra I))
  by_contra! h
  obtain ⟨n,hn⟩ := Ideal.exists_radical_pow_le_of_fg J (IsNoetherian.noetherian _)
  have he : I^n ≤ m*(I^n) := by
    intro x hx
    have e := fibre (hn (powers J.radical h n x hx)) n
    simpa only [term,coeff_monomial,Finsupp.single_eq_same] using e
  obtain ⟨a,ha,ha'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
    (I^n) (IsNoetherian.noetherian _) he
  have az : a = 0 := (mul_eq_zero.mp (show a*c^n = 0 from ha' _ (Ideal.pow_mem_pow hc _))).resolve_right
    (pow_ne_zero _ cn)
  change χ (a-1) = 0 at ha
  rw [az,map_sub,map_zero,map_one,zero_sub] at ha
  exact neg_ne_zero.mpr one_ne_zero ha

theorem sep {C : Type} [CommRing C] [Algebra ℂ C] [Algebra.FiniteType ℂ C]
    {J : Ideal C} {x : C} (h : x ∉ J.radical) :
    ∃ φ : C →ₐ[ℂ] ℂ, J ≤ RingHom.ker φ ∧ φ x ≠ 0 := by
  let _ := isJacobsonRing_of_finiteType (A := ℂ) (B := C)
  rw [Ideal.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨M,⟨le,hm⟩,hx⟩ := h
  let _ : Field (C ⧸ M) := Ideal.Quotient.field M
  let _ := finite_of_finite_type_of_isJacobsonRing ℂ (C ⧸ M)
  let φ : C ⧸ M →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ ℂ M),fun z hz => ?_,fun e => hx ?_⟩
  · change φ (Ideal.Quotient.mk M z) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le hz),map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (φ.injective (e.trans (map_zero _).symm))

theorem lift (φ : reesAlgebra I →ₐ[ℂ] ℂ) (n : ℕ) :
    ∃ q : A →ₗ[ℂ] ℂ, ∀ x (hx : x ∈ I^n), q x = φ (term n hx) := by
  let J := (I^n).restrictScalars ℂ
  let a : J →ₗ[ℂ] reesAlgebra I := {
    toFun := fun x => term n (I := I) (x := x.val) x.property
    map_add' := fun x y => Subtype.ext (map_add (monomial n) x.val y.val)
    map_smul' := fun z x => Subtype.ext (smul_monomial z n x.val).symm }
  obtain ⟨q,hq⟩ := (φ.toLinearMap.comp a).exists_extend
  exact ⟨q,fun x hx => LinearMap.congr_fun hq (⟨x,hx⟩ : J)⟩

theorem exists_dir [Algebra.FiniteType ℂ A] [IsDomain A] {c : A}
    (hc : c ∈ I) (cn : c ≠ 0) (χ : A →ₐ[ℂ] ℂ) : Nonempty (Initial I χ) := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  let _ := Algebra.FiniteType.trans (R := ℂ) (S := A) (A := reesAlgebra I) inferInstance inferInstance
  obtain ⟨x,hx,hn⟩ := direction hc cn χ
  obtain ⟨φ,hφ,nz⟩ := sep hn
  choose q hq using lift φ
  refine ⟨⟨q,?_,?_,x,by simpa using hx,by rwa [hq _ _ hx]⟩⟩
  · intro z
    have e : z-algebraMap ℂ A (χ z) ∈ RingHom.ker χ := by
      rw [RingHom.mem_ker,map_sub,χ.commutes]; exact sub_self _
    have a := hφ (Ideal.mem_map_of_mem (algebraMap A (reesAlgebra I)) e)
    rw [RingHom.mem_ker,map_sub,← IsScalarTower.algebraMap_apply ℂ A (reesAlgebra I),
      map_sub,φ.commutes,sub_eq_zero] at a
    rw [hq _ z (by rw [pow_zero,Ideal.one_eq_top]; trivial)]
    exact a
  intro i j a b ha hb
  have e : a*b ∈ I^(i+j) := by rw [pow_add]; exact Ideal.mul_mem_mul ha hb
  rw [hq _ _ e,hq _ _ ha,hq _ _ hb,prod ha hb,map_mul]

end Initial
end
end QS.LargeTilt
