module

public import QS.Lib.ClockEndBalanceIntegerDomain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Truncated Cauchy product. An unknown term of order greater
than half the target can contribute linearly, but two such terms
cannot contribute together. -/

public section

namespace QS.ClockCurve.Curve.IntegerJet

open ActiveClock IntermediateField LaurentSeries TaylorField MomentField

variable {u : Curve} {w : EndPlace u} {m d : ℕ} {x y : Ser} (J : IntegerJet w m d)

theorem high_pair {j : ℕ} (hj : j ≤ d) (hx : Higher w.o x J.cut) (hy : Higher w.o y J.cut) :
    J.coeff j (x*y) = 0 := by
  have h₀ : (j:ℚ)*J.ord ≤ d*J.ord :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) J.positive.le
  apply J.high
  exact (hx.mul_ge w.law hy.ge).mono (by unfold cut; linarith)

theorem shift_zero (hx : x ∈ w.reg) : J.coeff 0 (J.H*x) = 0 := by
  apply J.high
  rw [Nat.cast_zero,zero_mul]
  have hh := J.step
  rw [AtValue,map_zero,sub_zero] at hh
  exact hh.mul hx

theorem coeff_H (j : ℕ) : J.coeff j J.H = if j = 1 then 1 else 0 := by
  cases j with
  | zero => exact J.zero J.step
  | succ j =>
    have hv := J.shift j (c 1)
    rw [J.constant,map_one,mul_one] at hv
    simpa using hv

theorem product {j : ℕ} (hj : j ≤ d) (hx : J.Good x) (hy : J.Good y) :
    J.coeff j (x*y) = ∑ i ∈ Finset.range (j+1), J.coeff i x * J.coeff (j-i) y := by
  obtain ⟨a,b,r,hr,rfl⟩ := hx
  obtain ⟨e,g,s,hs,rfl⟩ := hy
  have he : (c a+c b*J.H+r)*(c e+c g*J.H+s) =
      c (a*e)+c (a*g+b*e)*J.H+c (b*g)*(J.H*J.H)+
      c a*s+c e*r+c b*(J.H*s)+c g*(J.H*r)+r*s := by
    simp only [map_add,map_mul]; ring
  have r₀ : J.coeff 0 r = 0 := J.high (hr.mono (by
    simp only [Nat.cast_zero,zero_mul]; exact J.positive.le.trans J.bounds.1))
  have r₁ : J.coeff 1 r = 0 := J.high (hr.mono (by simpa using J.bounds.1))
  have s₀ : J.coeff 0 s = 0 := J.high (hs.mono (by
    simp only [Nat.cast_zero,zero_mul]; exact J.positive.le.trans J.bounds.1))
  have s₁ : J.coeff 1 s = 0 := J.high (hs.mono (by simpa using J.bounds.1))
  rw [he,J.add,J.high_pair hj hr hs,add_zero]
  have h₀ := J.shift_zero J.step.regular
  have h₁ := J.shift_zero (J.regular hr)
  have h₂ := J.shift_zero (J.regular hs)
  have h₃ := hj.trans J.limits.2
  interval_cases j <;>
    norm_num only [J.add,J.mul_c,J.constant,J.coeff_H,J.shift,h₀,h₁,h₂,r₀,r₁,s₀,s₁,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,ite_true,ite_false]
    <;> ring

theorem coeff_D {j : ℕ} (hj : j ≤ d) (hx : J.Good x) (he : x ∈ u.E) (hp : J.Good u.P) :
    J.coeff j (derivative ℂ x) =
      ∑ i ∈ Finset.range (j+1), (-(m:ℂ)*i*J.coeff i x)*J.coeff (j-i) u.P := by
  have hh := J.product hj (hx.div_D he) hp
  simp only [div_mul_cancel₀ _ J.punit.1,J.euler _ he] at hh
  exact hh

end QS.ClockCurve.Curve.IntegerJet
