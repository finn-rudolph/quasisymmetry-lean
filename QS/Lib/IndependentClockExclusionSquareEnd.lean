module

public import QS.Lib.IndependentClockExclusionSquareLogs
public import QS.Lib.IndependentClockExclusionEndpoint
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Resolve the two quadratic responses, including the log degree
bounds in the full-speed resonance. -/

@[expose] public section

namespace QS.ClockExclusion.Square

open Corner

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {n A : K} {f T X U : ℕ → K} {h : Bool}

theorem Logs.tilt_bound (l : Logs h n A f T X U) (hn : n ≠ 0) :
    above (level h) X := by
  cases h
  · intro i hi
    have he : 2 < i := hi
    have hh := l.tilt (i-1)
    rw [l.spin_bound _ (show 1 < i-1 by omega),Nat.sub_add_cancel (by omega)] at hh
    simpa [hn] using hh
  apply descend l.tilt_fin
  intro i hi he
  have hh := l.tilt i
  rw [l.spin_bound _ hi,he (i+1) (by omega)] at hh
  apply mul_left_cancel₀ hn
  simp only [↓reduceIte] at hh
  linear_combination -hh/2

theorem Logs.tilt_lead (l : Logs h n A f T X U) (hn : n ≠ 0) :
    n*lead h X = if h then T (order h) else -T (order h) := by
  cases h
  · have hh := l.tilt 1
    norm_num [lead,order] at hh ⊢
    linear_combination hh/2
  have hh := l.tilt 0
  have ht : X 1 = 0 := l.tilt_bound hn 1 (by decide)
  norm_num [lead,order,ht] at hh ⊢
  linear_combination hh/2

theorem Logs.speed_bound (l : Logs h n A f T X U) (hn : n ≠ 0) :
    above (level h) U := by
  apply descend l.speed_fin
  intro i hi he
  have hh := l.speed l.spin_bound (l.tilt_bound hn) i hi
  rw [stress_read,he (i+1) (by omega)] at hh
  cases h <;> simp only [twiceRate,Bool.false_eq_true,↓reduceIte] at hh
  · linear_combination -hh/2
  linear_combination -hh/8

theorem Logs.final (l : Logs h n A f T X U) (hn : n ≠ 0) :
    (if h then 24 else -48)*T (order h)^2 +
      harmonic h n A (T (order h)) (lead h X) = 0 := by
  obtain ⟨hq,hm⟩ := l.top l.spin_bound (l.tilt_bound hn) (l.speed_bound hn)
  rwa [after_stress _ _ _ h hq] at hm

def Response (h : Bool) (n A : ℂ) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : ℂ →+* K) (f T X U : ℕ → K),
    Logs h (ι n) (ι A) f T X U

variable {m B : ℂ}

theorem Response.half (l : Response true m B) (hn : m ≠ 0) :
    ∃ v y, HalfZero m B v y := by
  obtain ⟨L,_,_,ι,F,V,Y,P,hh⟩ := l
  have hι := (map_ne_zero_iff ι ι.injective).mpr hn
  have ht := hh.tilt_lead hι
  have hm := hh.final hι
  simp only [harmonic,↓reduceIte] at ht hm
  have hf : 2*(-2*B)^2-3*B*(-2*B)-8*B*(-2*B) = 0 := by
    apply ι.injective
    simp only [map_sub,map_neg,map_pow,map_mul,map_ofNat,map_zero,← hh.v]
    linear_combination hm/12+3*ι B*ht
  refine ⟨-2*B,(-2*B)/m,by ring,by rw [mul_div_cancel₀ _ hn],?_⟩
  rw [show 3*m*B*(-2*B/m) = 3*B*(-2*B) by
    rw [show 3*m*B = 3*B*m by ring,mul_assoc,mul_div_cancel₀ _ hn]]
  exact hf

theorem Response.full (l : Response false m B) (hn : m ≠ 0) :
    ∃ v y, FullZero m B v y := by
  obtain ⟨L,_,_,ι,F,V,Y,P,hh⟩ := l
  have hι := (map_ne_zero_iff ι ι.injective).mpr hn
  have ht := hh.tilt_lead hι
  have hm := hh.final hι
  simp only [harmonic,Bool.false_eq_true,↓reduceIte] at ht hm
  have hf : -4*(-2*B)^2-2*B*(-(-2*B)) = 0 := by
    apply ι.injective
    simp only [map_sub,map_neg,map_pow,map_mul,map_ofNat,map_zero,← hh.v]
    linear_combination hm/12+2*ι B*ht
  refine ⟨-2*B,-(-2*B)/m,rfl,by rw [mul_div_cancel₀ _ hn],?_⟩
  rw [show 2*m*B*(-(-2*B)/m) = 2*B*(-(-2*B)) by
    rw [show 2*m*B = 2*B*m by ring,mul_assoc,mul_div_cancel₀ _ hn]]
  exact hf

end
end QS.ClockExclusion.Square
