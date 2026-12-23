module

public import QS.Lib.IndependentClockExclusionSquareLogs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Zero-rate test at R = 1, T* = 0. At t order zero, after X = 1, the leading spin at positive Z
degree a is constant in log t by C. Use Q and M at twice this degree. Reuse the integer rows
of the two zero-spin comparisons. No division by the first nonzero spin, no reality assumption
on r. -/

@[expose] public section

namespace QS.ClockExclusion.Square

open PressurePlace PressurePlace.Face

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def flatArgs (f : ℕ → K) (U V : K) :=
  values false f U 0 V (-V) V

theorem flat_zero (f : ℕ → K) (U V : K)
    (hq : atRow (flatArgs f U V) qRow 2 = 0)
    (hm : atRow (flatArgs f U V) mRow 2 = 0) : V = 0 := by
  rw [read q_check (by rfl)] at hq
  rw [read m_check (by rfl)] at hm
  simp only [qForm,mForm,flatArgs,Edge.prod,Edge.sum,Formula.val,val_power,p,u,w,t,a,b,r,e,
    values,Bool.false_eq_true,↓reduceIte] at hq hm
  push_cast at hq hm
  apply pow_eq_zero_iff (n := 2) (by decide) |>.mp
  linear_combination ((3*(f 4-3*f 3)-2)*hq-hm)/96

/-- The linear Q pivot, also used above the constant log coefficient
at the first possible quadratic contribution. -/
theorem flat_speed {U : ℕ → K} (f : ℕ → K) (h : ∃ j, above j U)
    (hq : ∀ i > 0, stress false f (U i) (U (i+1)) 0 = 0) : above 0 U := by
  apply descend h
  intro i hi he
  have hh := hq i hi
  rw [stress_read,he (i+1) (by omega)] at hh
  simp only [Bool.false_eq_true,↓reduceIte] at hh
  linear_combination -hh/6

theorem flat_spin {T : ℕ → K} (f : ℕ → K) (h : ∃ j, above j T)
    (hc : ∀ i, curl false f (T i) (jet true T i) (jet true (jet true T) i) = 0) :
    above 0 T := by
  apply descend h
  intro i hi he
  have hh := hc (i-1)
  rw [curl_read] at hh
  simp only [jet,Bool.false_eq_true,↓reduceIte,Nat.sub_add_cancel hi,
    he (i+1) (by omega)] at hh
  linear_combination hh/6

/-- Z degrees have been multiplied by a common denominator.
Here T and U are the deviations at t order zero. Only ask for a
coefficient equation after the lower terms involved have vanished. -/
structure Flat (f : ℕ → K) (T U : ℕ → ℕ → K) : Prop where
  start : T 0 = 0 ∧ U 0 = 0
  finite : ∀ a, (∃ j, above j (T a)) ∧ (∃ j, above j (U a))
  lower : ∀ a, (∀ d < a, T d = 0) → ∀ b, 0 < b → b < 2*a →
    (∀ d < b, U d = 0) → ∀ i, stress false f (U b i) (U b (i+1)) 0 = 0
  spin : ∀ a, 0 < a → (∀ d < a, T d = 0) → (∀ d < 2*a, U d = 0) →
    ∀ i, curl false f (T a i) (jet true (T a) i) (jet true (jet true (T a)) i) = 0
  twice : ∀ a, 0 < a → (∀ d < a, T d = 0) → (∀ d < 2*a, U d = 0) →
    above 0 (T a) →
    (∀ i > 0, stress false f (U (2*a) i) (U (2*a) (i+1)) 0 = 0) ∧
    (above 0 (U (2*a)) →
      let y := flatArgs f (U (2*a) 0) (T a 0)
      atRow y qRow 2 = 0 ∧ atRow y mRow 2 = 0)

variable {f : ℕ → K} {T U : ℕ → ℕ → K}

theorem Flat.before (l : Flat f T U) (a : ℕ) (ht : ∀ d < a, T d = 0) :
    ∀ b < 2*a, U b = 0 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb
    by_cases hz : b = 0
    · exact hz.symm ▸ l.start.2
    have hq := l.lower a ht b (Nat.pos_of_ne_zero hz) hb (fun d hd => ih d hd (hd.trans hb))
    have hu := flat_speed f (l.finite b).2 (fun i _ => hq i)
    funext i
    change U b i = 0
    cases i with
    | succ i => exact hu _ (by omega)
    | zero =>
      have hh := hq 0
      rw [stress_read,hu 1 (by decide)] at hh
      simp only [Bool.false_eq_true,↓reduceIte] at hh
      linear_combination -hh/6

theorem Flat.vanish (l : Flat f T U) : T = 0 ∧ U = 0 := by
  have ht : ∀ a, T a = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      by_cases hz : a = 0
      · exact hz.symm ▸ l.start.1
      have ha := Nat.pos_of_ne_zero hz
      have hu := l.before a ih
      have hc := flat_spin f (l.finite a).1 (l.spin a ha ih hu)
      obtain ⟨hq,hm⟩ := l.twice a ha ih hu hc
      obtain ⟨hq',hm'⟩ := hm (flat_speed f (l.finite (2*a)).2 hq)
      funext i
      cases i with
      | zero => exact flat_zero _ _ _ hq' hm'
      | succ i => exact hc _ (by omega)
  exact ⟨funext ht,funext fun b => l.before (b+1) (fun d _ => ht d) b (by omega)⟩

end
end QS.ClockExclusion.Square
