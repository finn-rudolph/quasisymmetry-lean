module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.Ring

/-! Transport a prime between affine charts by clearing powers of the
overlap coordinate. This does not require either chart to be normal. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {F B : Type} [Field F] [Algebra ℂ F] [CommRing B] [IsDomain B] [Algebra ℂ B]
  {A R : Subalgebra ℂ F} {u : A}

def Clear (u : A) (z : F) := ∃ (n : ℕ) (a : A), u.val^n*z = a.val

theorem Clear.base (a : A) : Clear u a.val := ⟨0,a,by rw [pow_zero,one_mul]⟩

theorem Clear.add {x y : F} (hx : Clear u x) (hy : Clear u y) : Clear u (x+y) := by
  obtain ⟨n,a,ha⟩ := hx
  obtain ⟨m,b,hb⟩ := hy
  refine ⟨n+m,u^m*a+u^n*b,?_⟩
  rw [Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_mul,Subalgebra.coe_pow,
    Subalgebra.coe_pow,← ha,← hb,pow_add]
  ring

theorem Clear.mul {x y : F} (hx : Clear u x) (hy : Clear u y) : Clear u (x*y) := by
  obtain ⟨n,a,ha⟩ := hx
  obtain ⟨m,b,hb⟩ := hy
  exact ⟨n+m,a*b,by rw [Subalgebra.coe_mul,← ha,← hb,pow_add]; ring⟩

variable (f : A →ₐ[ℂ] B) (good : ∀ x : R, Clear u x.val)

def overlap (f : A →ₐ[ℂ] B) (good : ∀ x : R, Clear u x.val) : Ideal R where
  carrier := {x | ∃ (n : ℕ) (a : A), u.val^n*x.val = a.val ∧ f a = 0}
  zero_mem' := ⟨0,0,by rw [Subalgebra.coe_zero,mul_zero]; rfl,map_zero _⟩
  add_mem' := by
    rintro x y ⟨n,a,ha,fa⟩ ⟨m,b,hb,fb⟩
    refine ⟨n+m,u^m*a+u^n*b,?_,by rw [map_add,map_mul,map_mul,fa,fb,mul_zero,mul_zero,add_zero]⟩
    rw [Subalgebra.coe_add,Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_mul,
      Subalgebra.coe_pow,Subalgebra.coe_pow,← ha,← hb,pow_add]
    ring
  smul_mem' := by
    rintro x y ⟨m,b,hb,fb⟩
    obtain ⟨n,a,ha⟩ := good x
    refine ⟨n+m,a*b,?_,by rw [map_mul,fb,mul_zero]⟩
    rw [smul_eq_mul,Subalgebra.coe_mul,Subalgebra.coe_mul,← ha,← hb,pow_add]
    ring

theorem overlap_test (hu : f u ≠ 0) {x : R} {n : ℕ} {a : A}
    (eq : u.val^n*x.val = a.val) : x ∈ overlap f good ↔ f a = 0 := by
  refine ⟨?_,fun h => ⟨n,a,eq,h⟩⟩
  rintro ⟨m,b,hb,fb⟩
  have e : u^m*a = u^n*b := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul,Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_pow,← eq,← hb]
    ring
  have h := congrArg f e
  rw [map_mul,map_mul,fb,mul_zero,map_pow] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hu)

theorem overlap_prime (hu : f u ≠ 0) : (overlap f good).IsPrime := by
  constructor
  · intro h
    have e : (1:R) ∈ overlap f good := by rw [h]; trivial
    exact one_ne_zero ((map_one f).symm.trans ((overlap_test f good hu (n := 0)
      (a := 1) (by rw [pow_zero,one_mul]; rfl)).mp e))
  intro x y he
  obtain ⟨n,a,ha⟩ := good x
  obtain ⟨m,b,hb⟩ := good y
  have h := (overlap_test f good hu (x := x*y) (n := n+m) (a := a*b)
    (by rw [Subalgebra.coe_mul,Subalgebra.coe_mul,← ha,← hb,pow_add]; ring)).mp he
  rw [map_mul,mul_eq_zero] at h
  exact Or.imp (overlap_test f good hu ha).mpr (overlap_test f good hu hb).mpr h

end
end QS.LargeTilt
