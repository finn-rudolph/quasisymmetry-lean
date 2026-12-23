module

public import QS.Lib.IndependentClockExpansionChart
public import QS.Lib.IndependentClockExpansionSubst
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.Ring

/-! Scale one independent coordinate by 1+W. The derivatives for
this substitution act in the original valuation ring. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open ActiveClock MomentField EulerLift PowerSeries

noncomputable section

variable {K : Type} [Field K] [CharZero K] {o : K → ℚ}

structure Partial (v : IsOrder o) where
  D : K → K
  add : ∀ a b, D (a+b) = D a + D b
  mul : ∀ a b, D (a*b) = D a*b + a*D b
  bounded : ∀ x, x ≠ 0 → OrdGe o (D x) (o x)
  unit : ∀ n : ℕ, n ≠ 0 → o n = 0

namespace Partial

variable {v : IsOrder o} (p : Partial v)

omit [CharZero K] in
theorem zero : p.D 0 = 0 := by simpa using p.add 0 0
omit [CharZero K] in
theorem one : p.D 1 = 0 := by simpa using p.mul 1 1

theorem bound {x : K} (h : OrdGe o x 0) (n : ℕ) : OrdGe o (P p.D n x) 0 := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    have hd : OrdGe o (p.D x) 0 := by
      by_cases hx : x = 0
      · exact .inl (by rw [hx,p.zero])
      exact (p.bounded _ hx).mono (h.resolve_left hx)
    have hn : OrdGe o (n:K) 0 := by
      by_cases h : n = 0
      · exact .inl (by simp [h])
      exact .of_eq (p.unit n h)
    rw [P,← Nat.cast_succ]
    exact (v.ge_div (v.ge_sub (ih hd) ((v.ge_mul hn (ih h)).mono (by simp)))
      (Nat.cast_ne_zero.mpr n.succ_ne_zero)).mono (by rw [p.unit _ n.succ_ne_zero,sub_zero])

def term (x : Disk v) (i : ℕ) : Disk v := ⟨P p.D i x,v.mem_valuationSubring.mpr
  (p.bound (v.mem_valuationSubring.mp x.2) i)⟩

def expand : Disk v →+* PowerSeries (Disk v) where
  toFun x := PowerSeries.mk (p.term x)
  map_zero' := by
    ext n : 1
    rw [coeff_mk,map_zero]
    apply Subtype.ext
    have hh := congrArg (coeff n) (EulerLift.plus p.D p.add 0 0)
    rw [zero_add,map_add,EulerLift.read] at hh
    exact (show P p.D n 0 = 0 by simpa using hh.symm)
  map_one' := by
    ext n : 1
    rw [coeff_mk,coeff_one]
    cases n with
    | zero => rw [ite_eq_left rfl]; rfl
    | succ n =>
      have hz (i : ℕ) : P p.D i 0 = 0 := by
        have hh := congrArg (coeff i) (EulerLift.plus p.D p.add 0 0)
        rw [zero_add,map_add,EulerLift.read] at hh
        simpa using hh.symm
      rw [ite_eq_right n.succ_ne_zero]
      apply Subtype.ext
      change P p.D (n+1) 1 = 0
      induction n with
      | zero => rw [P,p.one,hz];simp
      | succ n ih => rw [P,p.one,hz,ih];simp
  map_add' x y := by
    ext n : 1
    rw [coeff_mk,map_add,coeff_mk,coeff_mk]
    apply Subtype.ext
    change P p.D n ((x:K)+y) = P p.D n x+P p.D n y
    rw [← EulerLift.read,EulerLift.plus _ p.add,map_add,EulerLift.read,EulerLift.read]
  map_mul' x y := by
    ext n : 1
    rw [coeff_mk,coeff_mul]
    simp only [coeff_mk]
    apply v.valuationSubring.subtype_injective
    rw [map_sum]
    change P p.D n ((x:K)*y) = _
    rw [product _ p.add p.mul]
    exact Finset.sum_congr rfl fun _ _ => rfl

theorem initial (x : Disk v) : constantCoeff (p.expand x) = x := by
  change constantCoeff (PowerSeries.mk (p.term x)) = _
  rw [constantCoeff_mk]; rfl

theorem fixed (x : Disk v) (hx : p.D x = 0) : p.expand x = C x := by
  ext i : 1
  change coeff i (PowerSeries.mk (p.term x)) = _
  rw [coeff_mk,coeff_C]
  cases i with
  | zero => rw [ite_eq_left rfl]; rfl
  | succ i =>
    have hz (n : ℕ) : P p.D n 0 = 0 := by
      have hh := congrArg (coeff n) (EulerLift.plus p.D p.add 0 0)
      rw [zero_add,map_add,EulerLift.read] at hh
      simpa using hh.symm
    rw [ite_eq_right i.succ_ne_zero]
    apply Subtype.ext
    change P p.D (i+1) (x:K) = 0
    induction i with
    | zero => rw [P,hx,hz];simp
    | succ i ih => rw [P,hx,hz,ih];simp

theorem eigen (x : Disk v) (hx : p.D x = x) : p.expand x = C x*(1+X) := by
  rw [mul_add,mul_one]
  ext n : 1
  change coeff n (PowerSeries.mk (p.term x)) = _
  rw [coeff_mk,map_add,coeff_C_mul,coeff_X,coeff_C]
  match n with
  | 0 => simp; rfl
  | 1 =>
    simp
    apply Subtype.ext
    change P p.D 1 (x:K) = x
    rw [P,P,P,hx]; simp
  | n+2 =>
    simp
    apply Subtype.ext
    change P p.D (n+2) (x:K) = 0
    induction n with
    | zero => rw [P,hx];simp
    | succ n ih => rw [P,hx,ih];simp

end Partial
end
end QS.ClockExclusion.Expansion
