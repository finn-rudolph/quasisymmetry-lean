module

public import QS.Lib.ClockMixedPoleTransform
import Mathlib.Tactic.Ring

/-! Transform both frequency signs. A frequency m returns at degree 2m. -/

public section

namespace QS.ClockCurve.Curve.Mixed.Transform

open Polynomial (X C)
open scoped ComplexConjugate

variable {s : Parameters} {j : JetData} {u : ℂ} {m : ℕ}

theorem waves (v : s.Valid) (hu : conj u = u)
    (ha : s.amp m m = Complex.I*u/s.n*(-s.r)^m) (j : JetData) :
    pull s (j.cos s m m) = s.scale.cos (move s j) m u ∧
    pull s (j.sin s m m) = s.scale.sin (move s j) m u := by
  let z := (move s j).Z
  let a := Complex.I*u/s.n
  have ea : conj a = -a := by
    rw [show a = Complex.I*u/s.n from rfl,map_div₀,map_mul,hu,v.rn,Complex.conj_I,
      neg_mul,neg_div]
  have eg : pull s (j.growing s m m) = C a*z^m := by
    rw [JetData.growing,map_mul,num,map_pow,ha,map_mul,map_pow]
    change C a*C (-s.r)^m * pull s j.Z^m = C a*(C (-s.r)*pull s j.Z)^m
    rw [mul_pow,mul_assoc]
  have eo : pull s (j.opposite s m m) =
      -(C a*z^m*(C (s.scale.E^m)*X^(2*m))) := by
    have hh : C (conj (-s.r)) * C (-s.r) = C s.scale.E := by
      rw [← map_mul,map_neg,neg_mul_neg,mul_comm]
      rfl
    have hz : (C (conj (-s.r))*(C (-s.r)*X*(move s j).h)) =
        C s.scale.E*X^2*z := by
      rw [← hh,JetData.h]
      unfold z
      ring
    rw [JetData.opposite,map_mul,num,map_pow,map_mul,var,h,ha]
    change C (conj (a*(-s.r)^m))*(C (-s.r)*X*(move s j).h)^m = _
    rw [map_mul,ea,map_pow,map_mul,map_neg,map_pow,mul_assoc,← mul_pow,hz,
      mul_pow,mul_pow,← pow_mul,map_pow]
    ring
  have hi : C (-Complex.I)*C a = C (u/s.n) := by
    rw [← map_mul]
    unfold a
    rw [← mul_div_assoc,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  constructor
  · rw [JetData.cos,map_add,eg,eo,Scaled.cos]
    change _ = C a*z^m*(1-C (s.scale.E^m)*X^(2*m))
    ring
  · rw [JetData.sin,map_mul,num,map_sub,eg,eo,Scaled.sin]
    change _ = C (u/s.n)*z^m*(1+C (s.scale.E^m)*X^(2*m))
    rw [← hi]
    ring

/-- Only indices with actual exponents in Q, C or M need to be identified. -/
@[expose] def skip (i : ℕ) := i = 23 ∨ (31 ≤ i ∧ i ≤ 34) ∨ i = 38

theorem slot (v : s.Valid) (j : JetData) {i : ℕ} (hi : i < 39) (hu : ¬skip i) :
    pull s (j.slots s i) = s.scale.slots (move s j) i := by
  by_cases hb : i < 19
  · rw [Scaled.slots,ite_eq_left hb]
    exact basic s j hb
  by_cases hc : 25 ≤ i
  · have hh : j.slots s i = C (s.profile i) := by
      rw [JetData.slots]
      repeat rw [ite_eq_right (by omega)]
    rw [hh,num,Scaled.slots,v.profile_eq hc hi (fun e => hu (.inr (.inl e)))
      (fun e => hu (.inr (.inr e)))]
    repeat rw [ite_eq_right (by omega)]
  have hu' : i ≠ 23 := fun he => hu (.inl he)
  have he : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 24 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact (waves v v.real_A v.amp_A j).1
  · exact (waves v v.real_A v.amp_A j).2
  · exact (waves v v.real_B v.amp_B j).1
  · exact (waves v v.real_B v.amp_B j).2
  · exact (waves v v.real_G v.amp_G j).1

end QS.ClockCurve.Curve.Mixed.Transform
