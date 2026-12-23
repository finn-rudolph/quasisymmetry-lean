module

public import QS.Lib.IndependentClockExclusionSquareRead
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Read the zero-spin rows at both speeds. Half speed uses the weight 3s−a. Full speed uses the
top log² term. The actual profile entries need no reality or vanishing assumption beyond the
known value of E−j b₁₁. -/

@[expose] public section

namespace QS.ClockExclusion.Square

open PressurePlace PressurePlace.Face

noncomputable section

variable {K : Type*} [Field K]

/-- The Boolean is true at half speed. Entries 3 through 9 of the
stationary profile are unchanged. -/
def values (h : Bool) (f : ℕ → K) (U D V L H : K) : ℕ → K
  | 0 => if h then 1/2 else 0
  | 1 => U
  | 2 => if h then 0 else -1/2
  | 10 => D
  | 11 => V
  | 12 => L
  | 13 => H
  | 16 => 1
  | i => f i

def curl (h : Bool) (f : ℕ → K) (V L H : K) :=
  atRow (values h f 0 0 V L H) cRow 1

def argument (h : Bool) (f : ℕ → K) (U D V : K) :=
  values h f U D V (if h then -V else 0) (if h then V else 0)

def stress (h : Bool) (f : ℕ → K) (U D V : K) :=
  atRow (argument h f U D V) qRow 2

def moment (h : Bool) (f : ℕ → K) (U D V : K) :=
  atRow (argument h f U D V) mRow 2

variable [CharZero K] (f : ℕ → K) (U D V L H : K)

theorem curl_read (h : Bool) :
    curl h f V L H = if h then -6*H else -6*(L+H) := by
  rw [curl,read c_check (by rfl)]
  cases h <;>
    simp only [cForm,Edge.prod,Edge.sum,Formula.val,val_power,p,e,t,a,b,values,
      Bool.false_eq_true,↓reduceIte] <;> push_cast <;> ring

theorem stress_read (h : Bool) :
    stress h f U D V = 2*D-6*U+(if h then 24 else -2)*V^2 := by
  rw [stress,read q_check (by rfl)]
  cases h <;>
    simp only [qForm,Edge.prod,Edge.sum,Formula.val,val_power,p,u,w,t,a,b,argument,values,
      Bool.false_eq_true,↓reduceIte] <;> push_cast <;> ring

theorem moment_read (h : Bool) :
    moment h f U D V =
      if h then (48-18*(f 4-3*f 3))*U+(54*(f 4-3*f 3)-120)*V^2
      else (12-18*(f 4-3*f 3))*U+(-18*(f 4-3*f 3)-36)*V^2 := by
  rw [moment,read m_check (by rfl)]
  cases h <;>
    simp only [mForm,Edge.prod,Edge.sum,Formula.val,val_power,p,u,r,e,t,a,b,argument,values,
      Bool.false_eq_true,↓reduceIte] <;> push_cast <;> ring

def twiceRate (h : Bool) : K := if h then -1 else 2

theorem after_stress (h : Bool)
    (hq : stress h f U (twiceRate h*U) V = 0) :
    moment h f U (twiceRate h*U) V = (if h then 24 else -48)*V^2 := by
  rw [stress_read] at hq
  rw [moment_read]
  cases h <;> simp only [twiceRate,Bool.false_eq_true,↓reduceIte] at hq ⊢
  · linear_combination (-6+9*(f 4-3*f 3))*hq
  linear_combination (-6+9*(f 4-3*f 3)/4)*hq

end
end QS.ClockExclusion.Square
