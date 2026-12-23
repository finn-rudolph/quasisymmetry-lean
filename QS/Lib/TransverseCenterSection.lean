module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! A section on a ring of functions extends to fractions with denominator
restricting to one. This also handles a time change by any such factor. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Section

noncomputable section

variable {F A : Type} [Field F] [Algebra ℂ F] [CommRing A] [Algebra ℂ A]
  {R : Subalgebra ℂ F}

def Represents (σ : R →ₐ[ℂ] A) (y : F) (z : A) :=
  ∃ a b : R, a.val = b.val*y ∧ σ a = z ∧ σ b = 1

variable {σ : R →ₐ[ℂ] A} {x y : F} {a b : A}

theorem Represents.base (σ : R →ₐ[ℂ] A) (x : R) : Represents σ x.val (σ x) :=
  ⟨x,1,(one_mul _).symm,rfl,map_one σ⟩

theorem Represents.unique (h : Represents σ x a) (k : Represents σ x b) : a = b := by
  obtain ⟨s,t,e,rfl,ht⟩ := h
  obtain ⟨u,v,f,rfl,hv⟩ := k
  have he : s*v = u*t := Subtype.ext (by
    simp only [Subalgebra.coe_mul,e,f]; ring)
  simpa only [map_mul,hv,ht,mul_one] using congrArg σ he

theorem Represents.add (h : Represents σ x a) (k : Represents σ y b) :
    Represents σ (x+y) (a+b) := by
  obtain ⟨s,t,e,rfl,ht⟩ := h
  obtain ⟨u,v,f,rfl,hv⟩ := k
  refine ⟨s*v+u*t,t*v,?_,by rw [map_add,map_mul,map_mul,hv,ht,mul_one,mul_one],
    by rw [map_mul,hv,ht,one_mul]⟩
  simp only [Subalgebra.coe_mul,Subalgebra.coe_add,e,f]
  ring

theorem Represents.mul (h : Represents σ x a) (k : Represents σ y b) :
    Represents σ (x*y) (a*b) := by
  obtain ⟨s,t,e,rfl,ht⟩ := h
  obtain ⟨u,v,f,rfl,hv⟩ := k
  refine ⟨s*u,t*v,?_,map_mul _ _ _,by rw [map_mul,hv,ht,one_mul]⟩
  simp only [Subalgebra.coe_mul,e,f]
  ring

def domain (σ : R →ₐ[ℂ] A) : Subalgebra ℂ F where
  carrier := {x | ∃ z, Represents σ x z}
  add_mem' := by rintro x y ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,h.add k⟩
  mul_mem' := by rintro x y ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,h.mul k⟩
  zero_mem' := ⟨_,Represents.base σ 0⟩
  one_mem' := ⟨_,Represents.base σ 1⟩
  algebraMap_mem' c := ⟨_,Represents.base σ (algebraMap ℂ R c)⟩

theorem has (σ : R →ₐ[ℂ] A) (x : domain σ) : ∃ a, Represents σ x.val a := x.2

def restrict (σ : R →ₐ[ℂ] A) : domain σ →ₐ[ℂ] A where
  toFun x := (has σ x).choose
  map_zero' := ((has σ 0).choose_spec.unique (Represents.base σ 0)).trans (map_zero σ)
  map_one' := ((has σ 1).choose_spec.unique (Represents.base σ 1)).trans (map_one σ)
  map_add' x y := (has σ _).choose_spec.unique ((has σ x).choose_spec.add (has σ y).choose_spec)
  map_mul' x y := (has σ _).choose_spec.unique ((has σ x).choose_spec.mul (has σ y).choose_spec)
  commutes' c := ((has σ _).choose_spec.unique (Represents.base σ (algebraMap ℂ R c))).trans
    (σ.commutes c)

theorem restrict_base (x : R) (hx : x.val ∈ domain σ) :
    restrict σ ⟨_,hx⟩ = σ x :=
  (has σ _).choose_spec.unique (Represents.base σ x)

theorem base_mem (σ : R →ₐ[ℂ] A) (x : R) : x.val ∈ domain σ :=
  ⟨_,Represents.base σ x⟩

theorem stable [Nontrivial A] (D : Derivation ℂ R R) (E : Derivation ℂ A A)
    (d : F → F) (hd : ∀ a : R, d a.val = (D a).val)
    (prod : ∀ x y, d (x*y) = d x*y+x*d y)
    (he : ∀ a, σ (D a) = E (σ a))
    (q : R) (hq : σ q = 1) (y : domain σ) :
    ∃ h : d y.val/q.val ∈ domain σ,
      restrict σ ⟨_,h⟩ = E (restrict σ y) := by
  have rep : Represents σ y.val (restrict σ y) := (has σ y).choose_spec
  obtain ⟨a,b,e,h₁,h₂⟩ := rep
  have hn : q.val ≠ 0 := by
    intro hz
    exact zero_ne_one ((map_zero σ).symm.trans ((congrArg σ (show 0 = q from
      Subtype.ext hz.symm)).trans hq))
  have hr : Represents σ (d y.val/q.val) (E (restrict σ y)) := by
    refine ⟨D a*b-a*D b,b*b*q,?_,?_,by rw [map_mul,map_mul,h₂,hq,one_mul,one_mul]⟩
    · simp only [Subalgebra.coe_mul,Subalgebra.coe_sub,← hd,e,prod]
      rw [mul_assoc (b.val*b.val),mul_div_cancel₀ _ hn]
      ring
    rw [map_sub,map_mul,map_mul,he,he,h₂,h₁,E.map_one_eq_zero,mul_one,mul_zero,sub_zero]
  have h : d y.val/q.val ∈ domain σ := ⟨_,hr⟩
  exact ⟨h,(has σ ⟨_,h⟩).choose_spec.unique hr⟩

end
end QS.RankTransverse.V.Fast.Section
