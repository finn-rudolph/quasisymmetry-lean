module

public import QS.Lib.IndependentClockExclusionApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! First variations modulo the scalar polynomials through a test
order. This treats integral and nonintegral test orders together. -/

@[expose] public section

namespace QS.ClockExclusion.Parameter

open ActiveClock MomentField LaurentSeries TaylorField

noncomputable section

variable {u : Site} {t : Parameter u} {s : ℚ} {x y v w : Ser} {a b : ℂ}

structure Step (t : Parameter u) (s : ℚ) : Prop where
  pos : 0 < s
  upper : s ≤ 2
  dz : t.Reg s (u.P*t.z*t.z)

structure Var (t : Parameter u) (s : ℚ) (x : Ser) (a : ℂ) (v : Ser) : Prop where
  base : Higher u.o (x-c a) 0
  size : OrdGe u.o v s
  rem : t.Reg s (x-v)

def δ (t : Parameter u) (x : Ser) := derivative ℂ x*t.z

theorem raise (hx : Higher u.o x s) (hy : OrdGe u.o y 0) : Higher u.o (x*y) s :=
  (hx.mul_ge u.ho hy).mono (by simp)

theorem improve (hx : Higher u.o x 0) (hy : OrdGe u.o y s) : Higher u.o (x*y) s :=
  (hx.mul_ge u.ho hy).mono (by simp)

namespace Var

theorem bound (h : t.Var s x a v) : OrdGe u.o x 0 := by
  simpa only [sub_add_cancel] using u.ho.ge_add h.base.ge (u.bounded (C_mem _ a))

theorem const (t : Parameter u) (s : ℚ) (a : ℂ) : t.Var s (c a) a 0 :=
  ⟨.inl (sub_self _),.zero _,by rw [sub_zero]; exact scalar _ _ _⟩

theorem add (h : t.Var s x a v) (k : t.Var s y b w) : t.Var s (x+y) (a+b) (v+w) := by
  refine ⟨?_,u.ho.ge_add h.size k.size,?_⟩
  · rw [map_add]
    convert h.base.add u.ho k.base using 1
    ring
  convert h.rem.add k.rem using 1
  ring

theorem mul (h : t.Var s x a v) (k : t.Var s y b w) (hs : t.Step s) :
    t.Var s (x*y) (a*b) (c a*w+c b*v) := by
  have hh := h.rem.mul k.rem hs.pos.le hs.upper
  have hl := (improve h.base k.size).add u.ho (improve k.base h.size)
  have ht := hl.sub u.ho (improve (Higher.of_ge h.size hs.pos) k.size)
  refine ⟨?_,u.ho.ge_add
    ((u.ho.ge_mul (u.bounded (C_mem _ a)) k.size).mono (by simp))
    ((u.ho.ge_mul (u.bounded (C_mem _ b)) h.size).mono (by simp)),?_⟩
  · rw [map_mul]
    convert (raise h.base k.bound).add u.ho (raise k.base (u.bounded (C_mem _ a))) using 1
    ring
  convert hh.add (small ht) using 1
  ring

theorem smul (h : t.Var s x a v) (b : ℂ) : t.Var s (c b*x) (b*a) (c b*v) := by
  refine ⟨?_,(u.ho.ge_mul (u.bounded (C_mem _ b)) h.size).mono (by simp),?_⟩
  · rw [map_mul,← mul_sub,mul_comm]
    exact raise h.base (u.bounded (C_mem _ _))
  rw [← mul_sub]
  exact h.rem.smul b

end Var

theorem small_deriv (t : Parameter u) (hx : Higher u.o x s) (hm : x ∈ u.E) :
    Higher u.o (t.δ x) s := by
  rcases hx with hz|hz
  · unfold δ; rw [hz,map_zero,zero_mul]; exact .zero _ _
  have hg := u.loss hm (OrdGe.of_eq rfl) (neg_nonpos.mpr t.ordinary.positive.le)
    t.ordinary.drift.ge t.ordinary.speed.bound
  exact Higher.of_ge (u.ho.ge_mul hg t.ge_z) (by linarith)

theorem approx_mem (a b d : ℂ) (t : Parameter u) : t.approx a b d ∈ u.E :=
  add_mem (add_mem (C_mem _ _) (mul_mem (C_mem _ _) t.mem)) (mul_mem (C_mem _ _) (pow_mem t.mem 2))

theorem Reg.deriv (h : t.Reg s x) (hs : t.Step s) (hm : x ∈ u.E) : t.Reg s (t.δ x) := by
  obtain ⟨a,b,d,h⟩ := h
  have hd := t.small_deriv h (sub_mem hm (t.approx_mem a b d))
  have he := (hs.dz.smul b).add ((hs.dz.mul (t.var s) hs.pos.le hs.upper).smul (2*d))
  convert (small (t := t) hd).sub he using 1
  unfold δ approx
  simp only [map_sub,map_add,derivative_mul,show derivative ℂ (c a) = 0 from derivative_C _,
    show derivative ℂ (c b) = 0 from derivative_C _,show derivative ℂ (c d) = 0 from derivative_C _,
    sq,t.dz,map_mul,map_ofNat]
  ring

theorem Var.deriv (h : t.Var s x a v) (hs : t.Step s) (hm : x ∈ u.E) (hv : v ∈ u.E) :
    t.Var s (t.δ x) 0 (c (-(s:ℂ))*v) := by
  have ht := u.principal hv h.size (neg_lt_zero.mpr t.ordinary.positive)
    t.ordinary.drift t.ordinary.speed.bound
  have hz := (ht.mul_ge u.ho t.ge_z).mono (show s ≤ s+ -1+1 by linarith)
  have he := (improve t.initial h.size).mul_ge u.ho (u.bounded (u.rational s))
  have hd := h.rem.deriv hs (sub_mem hm hv)
  refine ⟨?_,(u.ho.ge_mul (u.bounded (C_mem _ _)) h.size).mono (by simp),?_⟩
  · have hh := t.small_deriv h.base (sub_mem hm (C_mem _ a))
    rw [map_zero,sub_zero]
    unfold δ at hh
    rwa [map_sub,show derivative ℂ (c a) = 0 from derivative_C _,sub_zero] at hh
  convert hd.add (small (hz.sub u.ho (he.mono (by simp)))) using 1
  unfold δ
  rw [map_sub,map_neg,map_ratCast]
  ring

end
end QS.ClockExclusion.Parameter
