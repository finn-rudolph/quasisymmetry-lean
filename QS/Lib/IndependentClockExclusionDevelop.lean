module

public import QS.Lib.IndependentClockExclusionRegular
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Algebraic Taylor development through a residue map. As for
TaylorField.taylorSeries_mul, the product formula follows by
differentiating once and inducting on coefficient index. -/

@[expose] public section

namespace QS.ClockExclusion

open PowerSeries

noncomputable section

structure Development (A K : Type*) [CommRing A] [Field K] where
  res : A →+* K
  d : A → A
  add : ∀ x y, d (x+y) = d x+d y
  mul : ∀ x y, d (x*y) = d x*y+x*d y
  one : d 1 = 0

namespace Development

variable {A K : Type*} [CommRing A] [Field K] (s : Development A K)

def part : ℕ → A → K
  | 0,x => s.res x
  | n+1,x => part n (s.d x)/((n:K)+1)

def series (x : A) : K⟦X⟧ := PowerSeries.mk (fun n => s.part n x)

theorem start (x : A) : constantCoeff (s.series x) = s.res x := by
  rw [← coeff_zero_eq_constantCoeff_apply,series,coeff_mk,part]

theorem next (x : A) (j : ℕ) :
    coeff (j+1) (s.series x) = coeff j (s.series (s.d x)) / ((j:K)+1) := by
  rw [series,series,coeff_mk,coeff_mk,part]

theorem plus (x y : A) : s.series (x+y) = s.series x+s.series y := by
  ext n
  induction n generalizing x y with
  | zero => simp only [coeff_zero_eq_constantCoeff_apply,s.start,map_add]
  | succ n ih => rw [s.next,s.add,ih,map_add,map_add,s.next,s.next,add_div]

theorem zero : s.series 0 = 0 := by
  have h := s.plus 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem constant {x : A} (h : s.d x = 0) : s.series x = C (s.res x) := by
  ext (_|n)
  · rw [coeff_zero_eq_constantCoeff_apply,s.start,coeff_zero_eq_constantCoeff_apply,constantCoeff_C]
  rw [s.next,h,s.zero,map_zero,zero_div,coeff_C]
  simp

theorem succ_ne [CharZero K] (j : ℕ) : (j:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j

theorem deriv [CharZero K] (x : A) : PowerSeries.derivative (s.series x) = s.series (s.d x) := by
  ext n
  rw [coeff_derivative,s.next]
  field_simp [succ_ne (K := K) n]

theorem times [CharZero K] (x y : A) : s.series (x*y) = s.series x*s.series y := by
  ext n
  induction n generalizing x y with
  | zero => simp only [coeff_zero_eq_constantCoeff_apply,s.start,map_mul]
  | succ n ih =>
    have he : PowerSeries.derivative (s.series x*s.series y) =
        s.series (s.d x)*s.series y+s.series x*s.series (s.d y) := by
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,s.deriv,s.deriv]
      ring
    rw [s.next,s.mul,s.plus,map_add,ih,ih,← map_add,← he,coeff_derivative]
    field_simp [succ_ne (K := K) n]

def hom [CharZero K] : A →+* K⟦X⟧ where
  toFun := s.series
  map_one' := by rw [s.constant s.one,map_one,map_one]
  map_mul' := s.times
  map_add' := s.plus
  map_zero' := s.zero

end Development
end
end QS.ClockExclusion
