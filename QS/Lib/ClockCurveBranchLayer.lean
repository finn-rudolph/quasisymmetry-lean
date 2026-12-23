module

public import QS.Lib.ClockCurveExclusionSecondHalf
public import QS.Lib.ClockCurveExclusionLift
public import QS.Lib.ClockCurveExclusionOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A window with indices 0, 1, 3/2 and s, for 3/2 < s ≤ 5/2.
At s > 2 we work modulo an unspecified multiple of h². It can only
affect the constant times quadratic term of a product. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Branch

open MomentField ActiveClock LaurentSeries TaylorField IntermediateField

noncomputable section

def rate (u : Curve) := -Complex.I*u.n

structure Base {u : Curve} (w : EndPlace u) where
  h : Ser
  m : Ser
  hn : h ≠ 0
  ho : w.o h = -w.o u.z
  mo : m = 0 ∨ w.o m = 3/2*w.o h
  hm : h ∈ u.E
  mm : m ∈ u.E
  dh : derivative ℂ h = c (rate u)*h
  dm : derivative ℂ m = c (rate u*(3/2))*m

variable {u : Curve} {w : EndPlace u}

theorem Base.pos (B : Base w) : 0 < w.o B.h := B.ho ▸ neg_pos.mpr w.pole

structure Layer {u : Curve} {w : EndPlace u} (B : Base w) where
  e : Ser
  ne : e ≠ 0
  em : e ∈ u.E
  lo : 3/2*w.o B.h < w.o e
  hi : w.o e ≤ 5/2*w.o B.h
  δ : ℂ
  χ : ℂ
  quad : (δ = 0 ∧ w.o e ≠ 2*w.o B.h) ∨ (δ = 1 ∧ e = B.h^2)
  cross : Higher w.o (B.h*B.m - c χ*e) (w.o e)

namespace Layer

variable {B : Base w} (l : Layer B)

def s : ℂ := ((-w.index l.e : ℚ) : ℂ)

def Tail (x : Ser) : Prop :=
  ∃ q : ℂ, (q = 0 ∨ 2*w.o B.h < w.o l.e) ∧ Higher w.o (x-c q*B.h^2) (w.o l.e)

def J (x : Ser) (a b d f : ℂ) : Prop :=
  l.Tail (x - (c a + c b*B.h + c d*B.m + c f*l.e))

variable {l} {x y : Ser} {a b d f A C D F : ℂ}

theorem Tail.of_gt (h : Higher w.o x (w.o l.e)) : l.Tail x :=
  ⟨0,Or.inl rfl,by simpa only [map_zero, zero_mul, sub_zero]⟩

theorem Tail.zero (l : Layer B) : l.Tail 0 := of_gt (Higher.zero _ _)

theorem Tail.add (hx : l.Tail x) (hy : l.Tail y) : l.Tail (x+y) := by
  obtain ⟨q,hq,hl⟩ := hx
  obtain ⟨r,hr,hm⟩ := hy
  refine ⟨q+r,?_,?_⟩
  · rcases hq with rfl|h
    · simpa only [zero_add]
    exact Or.inr h
  convert hl.add w.law hm using 1
  rw [map_add]
  ring

theorem Tail.smul (hx : l.Tail x) (a : ℂ) : l.Tail (c a*x) := by
  obtain ⟨q,hq,hl⟩ := hx
  refine ⟨a*q,hq.imp_left (fun h => by rw [h,mul_zero]),?_⟩
  have hh := hl.mul_ge w.law (w.mem.mp (w.const a))
  rw [add_zero] at hh
  convert hh using 1
  rw [map_mul]
  ring

theorem Tail.sub (hx : l.Tail x) (hy : l.Tail y) : l.Tail (x-y) := by
  convert hx.add (hy.smul (-1)) using 1
  rw [map_neg,map_one]
  ring

theorem Tail.large (hx : l.Tail x) : Higher w.o x (3/2*w.o B.h) := by
  obtain ⟨q,_,hl⟩ := hx
  have hh := w.law.ge_mul (w.mem.mp (w.const q))
    (OrdGe.of_eq (w.law.pow B.hn (n := 2)))
  simpa only [sub_add_cancel] using (hl.mono l.lo.le).add w.law
    (Higher.of_ge hh (by push_cast; linarith [B.pos]) : Higher w.o _ (3/2*w.o B.h))

theorem Tail.Der (hx : l.Tail x) (hm : x ∈ u.E) : l.Tail (derivative ℂ x) := by
  obtain ⟨q,hq,hl⟩ := hx
  refine ⟨q*(2*rate u),hq.imp_left (fun h => by rw [h,zero_mul]),?_⟩
  convert w.D_gt (sub_mem hm (mul_mem (C_mem _ _) (pow_mem B.hm 2))) hl using 1
  simp only [map_sub,pow_two,derivative_mul,derivative_C,B.dh,map_mul,map_ofNat]
  ring

theorem J.zero (l : Layer B) : l.J 0 0 0 0 0 := by
  simpa only [Layer.J,map_zero,zero_mul,add_zero,sub_zero] using Tail.zero l

theorem J.const (l : Layer B) (a : ℂ) : l.J (c a) a 0 0 0 := by
  rw [Layer.J,map_zero,zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero,sub_self]
  exact Tail.zero _

theorem J.h (l : Layer B) : l.J B.h 0 1 0 0 := by
  simp only [Layer.J,map_zero,map_one,one_mul,zero_mul,zero_add,add_zero,sub_self,Tail.zero]

theorem J.add (hx : l.J x a b d f) (hy : l.J y A C D F) :
    l.J (x+y) (a+A) (b+C) (d+D) (f+F) := by
  unfold Layer.J at *
  convert hx.add hy using 1
  simp only [map_add]
  ring

theorem J.sub (hx : l.J x a b d f) (hy : l.J y A C D F) :
    l.J (x-y) (a-A) (b-C) (d-D) (f-F) := by
  unfold Layer.J at *
  convert hx.sub hy using 1
  simp only [map_sub]
  ring

theorem J.smul (hx : l.J x a b d f) (r : ℂ) :
    l.J (c r*x) (r*a) (r*b) (r*d) (r*f) := by
  unfold Layer.J at *
  convert hx.smul r using 1
  simp only [map_mul]
  ring

theorem largeM (B : Base w) (a : ℂ) : OrdGe w.o (c a*B.m) (3/2*w.o B.h) := by
  simpa only [zero_add] using w.law.ge_mul (w.mem.mp (w.const a))
    (show OrdGe w.o B.m (3/2*w.o B.h) from B.mo.imp_right (fun h => h.ge))

theorem J.rem (hx : l.J x a b d f) :
    Higher w.o (x-c a-c b*B.h-c d*B.m) (3/2*w.o B.h) := by
  have he := w.law.ge_mul (w.mem.mp (w.const f)) (OrdGe.of_eq (rfl : w.o l.e = _))
  rw [zero_add] at he
  unfold Layer.J at hx
  convert hx.large.add w.law (Higher.of_ge he l.lo) using 1
  ring

theorem J.coef (hx : l.J 0 a b d f) : f = 0 := by
  have hr := hx.rem
  have hm := largeM B d
  have hb := w.law.ge_mul (w.mem.mp (w.const b)) (OrdGe.of_eq (rfl : w.o B.h = _))
  have ha : w.small (c a) := by
    unfold Place.small
    convert (((hr.mono (by linarith [B.pos] : (0:ℚ) ≤ 3/2*w.o B.h)).add w.law
      (Higher.of_ge hm (by linarith [B.pos]))).add w.law (Higher.of_ge hb (by linarith [B.pos]))).neg w.law using 1
    ring
  rw [ha.const_zero,map_zero,sub_zero] at hr
  have hz : Higher w.o (c b*B.h) (w.o B.h) := by
    convert ((hr.mono (by linarith [B.pos] : w.o B.h ≤ 3/2*w.o B.h)).add w.law
      (Higher.of_ge hm (by linarith [B.pos]))).neg w.law using 1
    ring
  have hb0 : b = 0 := by
    by_contra hn
    have hh := (map_ne_zero c).mpr hn
    have H := hz.resolve_left (mul_ne_zero hh B.hn)
    rw [w.law.mul _ _ hh B.hn,w.trivial _ hn,zero_add] at H
    exact lt_irrefl _ H
  rw [hb0,map_zero,zero_mul,sub_zero,zero_sub] at hr
  have hd : c d*B.m = 0 := by
    by_contra hn
    have H := hr.resolve_left (neg_ne_zero.mpr hn)
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    rw [w.law.neg hn,w.law.mul _ _ h₁ h₂,w.ord_c h₁,zero_add,B.mo.resolve_left h₂] at H
    exact lt_irrefl _ H
  obtain ⟨q,hq,hl⟩ := hx
  rw [ha.const_zero,hb0,map_zero,zero_mul,hd,add_zero,add_zero,zero_add,zero_sub] at hl
  have hf : Higher w.o (-(c f*l.e)) (w.o l.e) := by
    by_cases hn : q = 0
    · simpa only [hn,map_zero,zero_mul,sub_zero] using hl
    have H := hl.mono (hq.resolve_left hn).le
    have hh := w.law.ge_mul (w.mem.mp (w.const f)) (OrdGe.of_eq (rfl : w.o l.e = _))
    have hj : Higher w.o (c q*B.h^2) (2*w.o B.h) := by
      convert (H.sub w.law ((Higher.of_ge hh (by linarith [hq.resolve_left hn])).neg w.law)).neg w.law using 1
      ring
    have h₁ := (map_ne_zero c).mpr hn
    have hh' := hj.resolve_left (mul_ne_zero h₁ (pow_ne_zero 2 B.hn))
    rw [w.law.mul _ _ h₁ (pow_ne_zero 2 B.hn),w.trivial _ hn,zero_add,w.law.pow B.hn] at hh'
    norm_num at hh'
  by_contra hn
  have h₁ := (map_ne_zero c).mpr hn
  have hh := mul_ne_zero h₁ l.ne
  have H := hf.resolve_left (neg_ne_zero.mpr hh)
  rw [w.law.neg hh,w.law.mul _ _ h₁ l.ne,w.trivial _ hn,zero_add] at H
  exact lt_irrefl _ H

end Layer
end
end QS.ClockCurve.Curve.Branch
