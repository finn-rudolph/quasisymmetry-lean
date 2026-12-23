module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A first-order displacement from a polynomial section. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

open Polynomial

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]

theorem retract (φ : A →ₐ[ℂ] C) (t : A) (ht : Transcendental ℂ (φ t))
    (full : ∀ x : A, ∃ f : ℂ[X], φ x = aeval (φ t) f) :
    ∃ σ : A →ₐ[ℂ] A, (∀ x, φ (σ x) = φ x) ∧ σ t = t ∧
      ∀ x, φ x = 0 → σ x = 0 := by
  choose f hf using full
  have inj := transcendental_iff_injective.mp ht
  let g : A →ₐ[ℂ] ℂ[X] := {
    toFun := f
    map_zero' := inj (by rw [← hf,map_zero,map_zero])
    map_one' := inj (by rw [← hf,map_one,map_one])
    map_add' := fun x y => inj (by rw [← hf,map_add,map_add,← hf,← hf])
    map_mul' := fun x y => inj (by rw [← hf,map_mul,map_mul,← hf,← hf])
    commutes' := fun r => inj (by rw [← hf,φ.commutes,(aeval (φ t)).commutes]) }
  refine ⟨(aeval t).comp g,?_,?_,?_⟩
  · intro x
    change φ (aeval t (f x)) = φ x
    rw [← aeval_algHom_apply,← hf]
  · have eq : f t = X := inj (by rw [← hf,aeval_X])
    change aeval t (f t) = t
    rw [eq,aeval_X]
  intro x hx
  have eq : f x = 0 := inj (by rw [← hf,map_zero,hx])
  change aeval t (f x) = 0
  rw [eq,map_zero]

structure Difference (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] where
  up : A →ₐ[ℂ] B
  base : A →ₐ[ℂ] B
  sq : ∀ x y, (up x-base x)*(up y-base y) = 0

namespace Difference

variable (f : Difference A B)

def dx (x : A) := f.up x - f.base x

theorem scalar (r : ℂ) : f.dx (algebraMap ℂ A r) = 0 := by
  rw [dx,f.up.commutes,f.base.commutes,sub_self]

theorem nat (n : ℕ) : f.dx (n:A) = 0 := by rw [dx,map_natCast,map_natCast,sub_self]

theorem num (n : ℕ) [n.AtLeastTwo] : f.dx (ofNat(n) : A) = 0 := f.nat n

theorem one : f.dx 1 = 0 := by rw [dx,map_one,map_one,sub_self]

theorem zero : f.dx 0 = 0 := by rw [dx,map_zero,map_zero,sub_self]

theorem add (x y : A) : f.dx (x+y) = f.dx x + f.dx y := by
  simp only [dx,map_add]; ring

theorem sub (x y : A) : f.dx (x-y) = f.dx x - f.dx y := by
  simp only [dx,map_sub]; ring

theorem neg (x : A) : f.dx (-x) = -f.dx x := by rw [dx,dx,map_neg,map_neg]; ring

theorem mul (x y : A) : f.dx (x*y) = f.base x*f.dx y+f.base y*f.dx x := by
  simp only [dx,map_mul]
  linear_combination f.sq x y

theorem pow (x : A) (n : ℕ) : f.dx (x^n) = n*f.base x^(n-1)*f.dx x := by
  induction n with
  | zero => simp [f.one]
  | succ n ih =>
    rw [pow_succ,f.mul,map_pow,ih,Nat.succ_sub_one,Nat.cast_succ]
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one,pow_succ]; ring

theorem vanish (x : A) (hx : f.base x = 0) : f.dx x = f.up x :=
  by rw [dx,hx,sub_zero]

theorem nil (x y : A) : f.dx x * f.dx y = 0 := f.sq x y

end Difference
end
end QS.LargeTilt
