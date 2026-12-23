module

public import QS.Lib.IndependentClockExclusionObserveRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Both bounds at the second place follow from just Q and C.
At simultaneous poles Q forces twice the spin order plus the
momentum order to be 3. At a pole of spin alone the order must
be 3/2. Both contradict the sign at a pole. -/

public section

namespace QS.ClockExclusion.Site.Fibre.Watch

open ActiveClock MomentField Bounds

variable {u : Site} {f : Fibre u} (p : Watch f)

theorem v_bound : OrdGe p.o f.v 0 := by
  let := p.char
  by_contra hv
  obtain ⟨hn,hs⟩ := not_or.mp hv
  have sv : Special p.ho (f.v*f.v⁻¹) 1 := by rw [mul_inv_cancel₀ hn];exact .one _
  have sh := p.scaled_h hv
  have sd := p.log hn
  have se := p.scaled_dh hv
  rw [div_eq_mul_inv] at sh sd se
  by_cases hy : OrdGe p.o f.y 0
  · by_cases hy' : f.y = 0
    · have sg : Special p.ho (f.y^2*1) 0 := by rw [hy',zero_pow (by decide),zero_mul];exact .zero _
      obtain ⟨l,hl⟩ := Special.of_bound p.ho (p.log_bounded f.y)
      have hh := p.q sv sh sd se sg (p.inverse hv) (.one _) hl
      have he : (p.o f.v:p.L) = 3 := by unfold Q at hh;linear_combination hh/2
      have he' : p.o f.v = 3 := by exact_mod_cast he
      exact hs (by linarith)
    obtain ⟨t,ht⟩ := Special.of_bound p.ho hy
    have sg : Special p.ho (f.y^2*1) (t^2) := by rw [mul_one];exact ht.pow 2
    have hh := p.c hy' sv sh sd se sg (p.inverse hv) (.one _)
    norm_num [C] at hh
  obtain ⟨ht,hy'⟩ := not_or.mp hy
  have sg : Special p.ho (f.y^2*(f.y⁻¹)^2) 1 := by
    rw [← mul_pow,mul_inv_cancel₀ ht,one_pow];exact .one _
  have sr := (p.inverse hy).pow 2
  rw [zero_pow (by decide)] at sr
  have hh := p.q sv sh sd se sg (p.inverse hv) sr (p.log ht)
  have he : 2*(p.o f.y:p.L)+(p.o f.v:p.L) = 3 := by unfold Q at hh;linear_combination hh/8
  have he' : 2*p.o f.y+p.o f.v = 3 := by exact_mod_cast he
  linarith

theorem y_bound : OrdGe p.o f.y 0 := by
  let := p.char
  by_contra hy
  obtain ⟨ht,hs⟩ := not_or.mp hy
  have sg : Special p.ho (f.y^2*(f.y⁻¹)^2) 1 := by
    rw [← mul_pow,mul_inv_cancel₀ ht,one_pow];exact .one _
  have sr := (p.inverse hy).pow 2
  rw [zero_pow (by decide)] at sr
  obtain ⟨v,sv⟩ := Special.of_bound p.ho p.v_bound
  have sh := sv.add ((p.log ht).sub p.tilt)
  let h := v+((p.o f.y:p.L)-1)
  have sh' : Special p.ho f.h h := sh
  have sd := p.deriv sv.bound
  have se := p.deriv sh'.bound
  have lift {a : u.Res} {b : p.L} (ha : Special p.ho a b) : Special p.ho (a*1) b :=
    by rw [mul_one];exact ha
  have hq := p.q (lift sv) (lift sh') (lift sd) (lift se) sg (.one _) sr (p.log ht)
  have hc := p.c ht (lift sv) (lift sh') (lift sd) (lift se) sg (.one _) sr
  unfold Q at hq
  unfold C at hc
  have hh : h = -4/13 := by linear_combination -hc/26
  rw [hh] at hq
  have he : (p.o f.y:p.L) = 3/2 := by
    unfold h at hh
    linear_combination -(13/12)*(hq+4*hh)
  have he₂ : 2*(p.o f.y:p.L) = 3 := by rw [he];norm_num
  have he' : 2*p.o f.y = 3 := by exact_mod_cast he₂
  linarith

end QS.ClockExclusion.Site.Fibre.Watch
