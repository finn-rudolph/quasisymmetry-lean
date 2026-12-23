module

public import QS.Lib.ClockEndBalanceFifthRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exclude the 3/5 resonance by projecting all three rows at 6/5. -/

public section

namespace QS.ClockCurve.Curve

open Slice.Lift

variable {u : Curve} {w : EndPlace u} {t : ℂ}

theorem Square.fifth (s : Square w) (hk : w.o u.k = w.o u.z)
    (hx : w.small (u.x-c (-Complex.I*u.n))) (hg : u.g = -1)
    (ht : t^2 = u.g) (hf : s.f.order = 3/5) {H : ℂ} (hH : H ≠ 0)
    (hp : s.f.Has u.P (Complex.I*u.n) (-6*(Complex.I*u.n)*H))
    (hy : s.f.Has (u.Y/u.k) t (5*t*H)) : (224:ℂ) = 0 := by
  have hn : t ≠ 0 := by intro ht'; rw [ht',hg] at ht; norm_num at ht
  obtain ⟨r,d,hz⟩ := s.f.phase hk (s.first hp).regular hn
  obtain ⟨a₁,e₁,ha,ha'⟩ := s.modes hk hz (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  obtain ⟨a₂,e₂,hb,hb'⟩ := s.modes hk hz (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
  obtain ⟨a₃,e₃,he,_⟩ := s.modes hk hz (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 1)
  obtain ⟨a₄,e₄,hh,_⟩ := s.modes hk hz (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3)
  let v : Fifth.Args := ⟨⟨u,t,H,r,a₁,a₂,a₃,a₄⟩,
    s.l.coeff u.P / (-(Complex.I*u.n)),s.l.coeff (u.Y/u.k)/t,e₁,e₂,e₃,e₄⟩
  have hp' : s.Has u.P (Complex.I*u.n) (Fifth.a.val v.env) (Fifth.A.val v.env) := by
    change s.Has _ _ (((-6:ℤ):ℂ)*(Complex.I*u.n*H))
      (((-1:ℤ):ℂ)*(Complex.I*u.n*(s.l.coeff u.P / (-(Complex.I*u.n)))))
    push_cast
    rw [← mul_assoc (-6 : ℂ) (Complex.I*u.n) H,neg_one_mul,← neg_mul (Complex.I*u.n),mul_div_cancel₀ _
      (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero u.nn))]
    exact ⟨hp,rfl⟩
  have hy' : s.Has (u.Y/u.k) t (Fifth.b.val v.env) (Fifth.B.val v.env) := by
    change s.Has _ _ (((5:ℤ):ℂ)*(t*H)) (t*(s.l.coeff (u.Y/u.k)/t))
    rw [Int.cast_ofNat,← mul_assoc,mul_div_cancel₀ _ hn]
    exact ⟨hy,rfl⟩
  exact v.rows ht hg (Fifth.Args.input (v := v) hk hf (s.tilt hk hf hx hp hy)
    hp' hy' ha ha' hb hb' he hh) hH

theorem Fraction.fifth (f : Fraction w) (hk : w.o u.k = w.o u.z)
    (hx : w.small (u.x-c (-Complex.I*u.n))) (hg : u.g = -1)
    (ht : t^2 = u.g) {a b : ℂ} (hf : f.order = 3/5) (hb : b ≠ 0)
    (hp : w.small ((u.P-c (Complex.I*u.n))/f.e-c a))
    (hy : w.small ((u.Y/u.k-c t)/f.e-c b))
    (he : 5*Complex.I*a+6*u.n*b*t = 0) : (224:ℂ) = 0 := by
  have hn : t ≠ 0 := by intro ht'; rw [ht',hg] at ht; norm_num at ht
  have ho : w.o f.e < -w.o u.k := by
    rw [order,EndPlace.index,← hk,← neg_div] at hf
    have hh := (div_eq_iff f.pole.ne).mp hf
    linarith [f.pole]
  obtain ⟨l⟩ := w.projection _ (pow_ne_zero 2 f.nz)
  let s : Square w := ⟨f,ho,l⟩
  have h₁ : a = -6*(Complex.I*u.n)*(b/(5*t)) := by
    field_simp
    linear_combination -Complex.I*t*he + 5*a*t*Complex.I_sq + 6*Complex.I*u.n*b*(ht.trans hg)
  have h₂ := mul_ne_zero (by norm_num : (5:ℂ) ≠ 0) hn
  apply s.fifth hk hx hg ht hf (div_ne_zero hb h₂)
  · rw [← h₁]
    exact f.raw (b := 0) (by rwa [map_zero,zero_div,sub_zero])
  · rw [mul_div_cancel₀ _ h₂]
    exact f.raw (b := 0) (by rwa [map_zero,zero_div,sub_zero])

end QS.ClockCurve.Curve
