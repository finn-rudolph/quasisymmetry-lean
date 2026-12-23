module

public import QS.Lib.IndependentClockExclusionJetBootstrap
public import QS.Lib.ActiveClockFieldPacked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coefficients in the field F (order zero on every nonzero element).
This permits keeping the actual oscillator variables in the evaluation
of the final identities instead of Taylor expanding them. -/

@[expose] public section

namespace QS.ClockExclusion.Parameter

open ActiveClock MomentField

noncomputable section

variable {u : Site} {t : Parameter u} {x y a b d e f g : Ser}

structure Fits (t : Parameter u) (x a b d : Ser) : Prop where
  am : a ∈ u.F
  bm : b ∈ u.F
  dm : d ∈ u.F
  err : Higher u.o (x-(a+b*t.z+d*t.z^2)) 2

namespace Fits

theorem const (t : Parameter u) (h : a ∈ u.F) : t.Fits a a 0 0 :=
  ⟨h,zero_mem _,zero_mem _,.inl (by ring)⟩

theorem variable_z (t : Parameter u) : t.Fits t.z 0 1 0 :=
  ⟨zero_mem _,one_mem _,zero_mem _,.inl (by ring)⟩

theorem poly_bound (h : t.Fits x a b d) : OrdGe u.o (a+b*t.z+d*t.z^2) 0 :=
  u.ho.ge_add (u.ho.ge_add (u.bounded h.am)
    ((u.ho.ge_mul (u.bounded h.bm) t.zbound).mono (by norm_num)))
    ((u.ho.ge_mul (u.bounded h.dm) (u.ho.ge_pow t.zbound 2)).mono (by norm_num))

theorem bound (h : t.Fits x a b d) : OrdGe u.o x 0 := by
  simpa only [sub_add_cancel] using u.ho.ge_add (h.err.ge.mono (by norm_num : (0:ℚ) ≤ 2)) h.poly_bound

theorem add (h : t.Fits x a b d) (k : t.Fits y e f g) : t.Fits (x+y) (a+e) (b+f) (d+g) := by
  refine ⟨add_mem h.am k.am,add_mem h.bm k.bm,add_mem h.dm k.dm,?_⟩
  convert h.err.add u.ho k.err using 1
  ring

theorem sub (h : t.Fits x a b d) (k : t.Fits y e f g) : t.Fits (x-y) (a-e) (b-f) (d-g) := by
  refine ⟨sub_mem h.am k.am,sub_mem h.bm k.bm,sub_mem h.dm k.dm,?_⟩
  convert h.err.sub u.ho k.err using 1
  ring

theorem mul (h : t.Fits x a b d) (k : t.Fits y e f g) :
    t.Fits (x*y) (a*e) (a*f+b*e) (a*g+b*f+d*e) := by
  refine ⟨mul_mem h.am k.am,add_mem (mul_mem h.am k.bm) (mul_mem h.bm k.am),
    add_mem (add_mem (mul_mem h.am k.dm) (mul_mem h.bm k.bm)) (mul_mem h.dm k.am),?_⟩
  have hl := (raise h.err k.bound).add u.ho (raise k.err h.poly_bound)
  have hb := u.ho.ge_add (u.bounded (add_mem (mul_mem h.bm k.dm) (mul_mem h.dm k.bm)))
    ((u.ho.ge_mul (u.bounded (mul_mem h.dm k.dm)) t.zbound).mono (by norm_num))
  have ht : Higher u.o (t.z^3*(b*g+d*f+d*g*t.z)) 2 :=
    Higher.of_ge (u.ho.ge_mul (u.ho.ge_pow t.ge_z 3) hb) (by norm_num)
  convert hl.add u.ho ht using 1
  ring

theorem small (h : Higher u.o x 2) : t.Fits x 0 0 0 :=
  ⟨zero_mem _,zero_mem _,zero_mem _,by simpa only [zero_mul,add_zero,sub_zero] using h⟩

theorem base (h : t.Fits x a b d) : Higher u.o (x-a) 0 := by
  have hb := raise t.zpos (u.bounded h.bm)
  have hd := raise (raise t.zpos t.zbound) (u.bounded h.dm)
  convert (h.err.mono (by norm_num : (0:ℚ) ≤ 2)).add u.ho (hb.add u.ho hd) using 1
  ring

theorem zero (h : t.Fits 0 a b d) : a = 0 ∧ b = 0 ∧ d = 0 := by
  have ha : a = 0 := by
    have he := h.base.neg u.ho
    rw [zero_sub,neg_neg] at he
    exact u.trivial h.am he
  have hh := h.err.neg u.ho
  rw [ha,zero_add,zero_sub,neg_neg] at hh
  have hb : b = 0 := by
    have hd : Higher u.o (d*t.z^2) 1 :=
      Higher.of_ge (u.ho.ge_mul (u.bounded h.dm) (u.ho.ge_pow t.ge_z 2)) (by norm_num)
    have he := (hh.mono (by norm_num : (1:ℚ) ≤ 2)).sub u.ho hd
    rw [add_sub_cancel_right] at he
    exact u.trivial h.bm ((shift u.ho t.nz he).mono (by rw [t.order]; norm_num))
  rw [hb,zero_mul,zero_add] at hh
  exact ⟨ha,hb,u.trivial h.dm ((shift u.ho (pow_ne_zero 2 t.nz) hh).mono (by
    rw [u.ho.pow t.nz,t.order]; norm_num))⟩

end Fits
end
end QS.ClockExclusion.Parameter
