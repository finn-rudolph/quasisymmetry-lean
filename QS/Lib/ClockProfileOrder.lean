module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Data.Rat.Sqrt
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Work integrally for the two specializations of the minors. With the
leading coefficient c of the quadratic, G = c g satisfies G² = a + b G.
The recurrence may divide by fixed nonzero elements, so we also use the
same basis over the rationals. -/

@[expose] public section

namespace QS.ClockProfile

inductive Kind where
  | fast
  | linear

namespace Kind

def a : Kind → ℤ
  | fast => 3684
  | linear => -48148811695600

def b : Kind → ℤ
  | fast => 172
  | linear => -14984849

def c : Kind → ℤ
  | fast => 1228
  | linear => 8497225

def prime : Kind → ℕ
  | fast => 65519
  | linear => 65449

def image : Kind → ℕ
  | fast => 30538
  | linear => 28575

variable (s : Kind)

abbrev O := QuadraticAlgebra ℤ s.a s.b
abbrev K := QuadraticAlgebra ℚ (s.a : ℚ) (s.b : ℚ)

def Root (z : ℂ) : Prop := z^2 = (s.a : ℂ) + (s.b : ℂ)*z

/-- Only use this map when the generator satisfies its equation. -/
def specialize {L : Type} [CommRing L] (z : L) (hz : z^2 = (s.a : L) + (s.b : L)*z) :
    s.O →+* L where
  toFun x := (x.re : L) + (x.im : L)*z
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_mul, Int.cast_add]
    linear_combination -(x.im : L)*y.im*hz

/-- The reduction is on the integral order, with c times the given image of g. -/
def reduce : s.O →+* ZMod s.prime :=
  s.specialize ((s.c : ZMod s.prime) * s.image) (by cases s <;> decide +kernel)

theorem nonsquare : ¬IsSquare ((s.b : ℚ)^2 + 4*(s.a : ℚ)) := by
  cases s <;> decide +kernel

variable {s} {z : ℂ}

namespace Root

noncomputable def emb (hz : s.Root z) := s.specialize z hz

noncomputable def rat (hz : s.Root z) : s.K →+* ℂ where
  toFun x := (x.re : ℂ) + (x.im : ℂ)*z
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Rat.cast_mul, Rat.cast_add,
      Rat.cast_intCast]
    unfold Root at hz
    linear_combination -(x.im : ℂ)*y.im*hz

theorem irrational (hz : s.Root z) (q : ℚ) : (q : ℂ) ≠ z := by
  intro h
  apply s.nonsquare
  refine ⟨2*q-s.b, ?_⟩
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [h]
  unfold Root at hz
  linear_combination -4*hz

theorem injective (hz : s.Root z) : Function.Injective hz.emb := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  change (x.re : ℂ) + x.im*z = 0 at hx
  by_cases hi : x.im = 0
  · rw [hi,Int.cast_zero,zero_mul,add_zero] at hx
    exact QuadraticAlgebra.ext (Int.cast_eq_zero.mp hx) hi
  · exfalso
    apply hz.irrational (-(x.re : ℚ)/x.im)
    push_cast
    apply (div_eq_iff (by exact_mod_cast hi : (x.im : ℂ) ≠ 0)).mpr
    linear_combination -hx

theorem domain (hz : s.Root z) : IsDomain s.O :=
  Function.Injective.isDomain hz.emb hz.injective

end Root
end Kind
end QS.ClockProfile
