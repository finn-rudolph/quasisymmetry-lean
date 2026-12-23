module

public import QS.Lib.IndependentClockExclusionSquareWindow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Logarithmic comparison for the lone second pair. Use derivatives
at ℓ = 0, hence the shift is the logarithmic derivative. T is the
spin at Z³t, X is the tilt at Z⁴t², U is the speed at Z⁶t². Retain
both log degrees at the resonant endpoint. -/

@[expose] public section

namespace QS.ClockExclusion.Square

noncomputable section

variable {K : Type*} [Field K]

def above (j : ℕ) (x : ℕ → K) := ∀ i > j, x i = 0

theorem descend {x : ℕ → K} (hx : ∃ j, above j x) (k : ℕ)
    (step : ∀ i > k, above i x → x i = 0) : above k x := by
  obtain ⟨j,hj⟩ := hx
  induction j with
  | zero => exact fun i hi => hj i (by omega)
  | succ j ih =>
    by_cases he : j+1 ≤ k
    · exact fun i hi => hj i (by omega)
    apply ih
    intro i hi
    rcases (show j+1 ≤ i by omega).eq_or_lt with rfl|ht
    · exact step _ (by omega) hj
    exact hj i ht

def order (half : Bool) := if half then 0 else 1
def level (half : Bool) := if half then 0 else 2
def lead (half : Bool) (x : ℕ → K) := if half then x 0 else x 2/2

def jet (half : Bool) (x : ℕ → K) (i : ℕ) :=
  x (i+1)-(if half then x i else 0)

def harmonic (half : Bool) (n A v x : K) :=
  if half then -36*n*A*x-96*A*v else -24*n*A*x

/-- Only the local equations used from the expansion. The speed equations above log² (above log⁰
at half speed) are homogeneous. The term with the tilt in the last equation comes from
(1−X)(1+U) in the second harmonic. -/
structure Logs (half : Bool) (n A : K) (f T X U : ℕ → K) : Prop where
  spin_fin : ∃ j, above j T
  tilt_fin : ∃ j, above j X
  speed_fin : ∃ j, above j U
  spin : ∀ i, curl half f (T i) (jet half T i) (jet half (jet half T) i) =
    if i = 0 then 12*A else 0
  tilt : ∀ i, n*(X (i+1)-(if half then 2*X i else 0)) = -2*T i
  speed : above (order half) T → above (level half) X →
    ∀ i > level half, stress half f (U i) (twiceRate half*U i+U (i+1)) 0 = 0
  top : above (order half) T → above (level half) X → above (level half) U →
    let v := T (order half)
    let y := lead half U
    stress half f y (twiceRate half*y) v = 0 ∧
      moment half f y (twiceRate half*y) v + harmonic half n A v (lead half X) = 0

variable [CharZero K] {n A : K} {f T X U : ℕ → K} {h : Bool}

theorem Logs.spin_bound (l : Logs h n A f T X U) : above (order h) T := by
  apply descend l.spin_fin
  intro i hi he
  cases h
  · have hf : 1 < i := hi
    have hh := l.spin (i-1)
    rw [curl_read,ite_eq_right (by omega : i-1 ≠ 0)] at hh
    simp only [jet,Bool.false_eq_true,↓reduceIte,Nat.sub_add_cancel hf.le,
      he (i+1) (by omega)] at hh
    linear_combination -hh/6
  have hf : 0 < i := hi
  have hh := l.spin i
  rw [curl_read,ite_eq_right (by omega : i ≠ 0)] at hh
  simp only [jet,↓reduceIte,he (i+1) (by omega),he (i+1+1) (by omega)] at hh
  linear_combination -hh/6

theorem Logs.v (l : Logs h n A f T X U) : T (order h) = -2*A := by
  have hh := l.spin 0
  rw [curl_read,ite_eq_left rfl] at hh
  have he := l.spin_bound
  cases h
  · have ht : T 2 = 0 := he 2 (by decide)
    norm_num [jet,order,ht] at hh ⊢
    linear_combination -hh/6
  have ht : T 2 = 0 := he 2 (by decide)
  have hu : T 1 = 0 := he 1 (by decide)
  norm_num [jet,order,ht,hu] at hh ⊢
  linear_combination -hh/6

end
end QS.ClockExclusion.Square
