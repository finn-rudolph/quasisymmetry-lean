module

public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring

/-! The scaled span for the proof of `ZeroPairingJoin`. The small parameter h has
inverse λ. A multiplier with a nonvanishing limiting jet remains such after
adding h times a bounded coefficient. This suffices for the finite generation
argument, even when its limiting value is zero. -/

@[expose] public section

namespace QS.Meridian.High

variable {A : Type} [CommRing A]

structure Scale (A : Type) [CommRing A] where
  C : Subring A
  h : A
  l : A
  hl : h * l = 1
  hc : h ∈ C
  good : A → Prop
  one : good 1
  mul : ∀ {x y}, good x → good y → good (x*y)
  coeff : ∀ {x}, good x → x ∈ C
  regular : ∀ {x y}, good x → x*y = 0 → y = 0
  perturb : ∀ {x y}, good x → y ∈ C → good (x + h * y)

namespace Scale

variable (a : Scale A)

/-- A linear span with bounded coefficients, before clearing denominators. -/
inductive Span (z : List A) : A → Prop
  | mem {x} : x ∈ z → Span z x
  | zero : Span z 0
  | add {x y} : Span z x → Span z y → Span z (x+y)
  | mul {c x} : c ∈ a.C → Span z x → Span z (c*x)

/-- Saturate by the multiplicative set of detectable coefficients. -/
def B (z : List A) (x : A) : Prop := ∃ c, a.good c ∧ a.Span z (c*x)

def Low (z : List A) (x : A) : Prop := a.B z (a.l*x)

variable {a} {x y c : A} {z : List A}

theorem B.mem (hx : x ∈ z) : a.B z x := ⟨1,a.one,by rw [one_mul]; exact .mem hx⟩
theorem B.zero : a.B z 0 := ⟨1,a.one,by rw [mul_zero]; exact .zero⟩

theorem B.add (hx : a.B z x) (hy : a.B z y) : a.B z (x+y) := by
  obtain ⟨c,hc,hx⟩ := hx
  obtain ⟨d,hd,hy⟩ := hy
  exact ⟨c*d,a.mul hc hd,by
    rw [show c*d*(x+y) = d*(c*x)+c*(d*y) by ring]
    exact .add (.mul (a.coeff hd) hx) (.mul (a.coeff hc) hy)⟩

theorem B.mul (hx : a.B z x) (hc : c ∈ a.C) : a.B z (c*x) := by
  obtain ⟨d,hd,hx⟩ := hx
  exact ⟨d,hd,by rw [mul_left_comm]; exact .mul hc hx⟩

theorem B.neg (hx : a.B z x) : a.B z (-x) := by
  simpa only [neg_mul, one_mul] using hx.mul (a.C.neg_mem a.C.one_mem)

theorem B.sub (hx : a.B z x) (hy : a.B z y) : a.B z (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem B.cancel (hc : a.good c) (hx : a.B z (c*x)) : a.B z x := by
  obtain ⟨d,hd,hx⟩ := hx
  exact ⟨d*c,a.mul hd hc,by rw [mul_assoc]; exact hx⟩

theorem B.low (hx : a.B z x) : a.Low z (a.h*x) := by
  unfold Low
  rwa [← mul_assoc, mul_comm a.l, a.hl, one_mul]

theorem Low.b (hx : a.Low z x) : a.B z x := by
  simpa only [← mul_assoc, a.hl, one_mul] using B.mul hx a.hc

theorem Low.add (hx : a.Low z x) (hy : a.Low z y) : a.Low z (x+y) := by
  unfold Low; rw [mul_add]; exact B.add hx hy

theorem Low.sub (hx : a.Low z x) (hy : a.Low z y) : a.Low z (x-y) := by
  unfold Low; rw [mul_sub]; exact B.sub hx hy

theorem Low.mul (hx : a.Low z x) (hc : c ∈ a.C) : a.Low z (c*x) := by
  unfold Low; rw [mul_left_comm]; exact B.mul hx hc

theorem Low.cancel (hc : a.good c) (hx : a.Low z (c*x)) : a.Low z x := by
  unfold Low at *
  rw [mul_left_comm] at hx
  exact B.cancel hc hx

theorem Span.b (hx : a.Span z x) : a.B z x := ⟨1,a.one,by rwa [one_mul]⟩

theorem Span.tail (hx : a.Span (y :: z) x) :
    ∃ c ∈ a.C, ∃ v, a.Span z v ∧ x = c*y + v := by
  induction hx with
  | @mem x hx =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨1,a.C.one_mem,0,.zero,by ring⟩
    · exact ⟨0,a.C.zero_mem,x,.mem h,by ring⟩
  | zero => exact ⟨0,a.C.zero_mem,0,.zero,by ring⟩
  | add _ _ hi hj =>
    obtain ⟨c,hc,u,hu,rfl⟩ := hi
    obtain ⟨d,hd,v,hv,rfl⟩ := hj
    exact ⟨c+d,a.C.add_mem hc hd,u+v,.add hu hv,by ring⟩
  | @mul c x hc _ hi =>
    obtain ⟨d,hd,v,hv,rfl⟩ := hi
    exact ⟨c*d,a.C.mul_mem hc hd,c*v,.mul hc hv,by ring⟩

theorem B.drop (hy : a.Low (y :: z) y) (hx : a.B (y :: z) x) : a.B z x := by
  obtain ⟨c,hc,hc'⟩ := hy
  obtain ⟨d,hd,v,hv,he⟩ := hc'.tail
  have hy' : a.B z y := by
    refine B.cancel (a.perturb hc (a.C.neg_mem hd)) ?_
    rw [show (c+a.h*(-d))*y = a.h*v by
      rw [show v = c * (a.l * y) - d*y from (eq_sub_iff_add_eq.mpr (by rw [he, add_comm]))]
      calc _ = (a.h*a.l)*(c*y) - a.h*(d*y) := by rw [a.hl]; ring
        _ = _ := by ring]
    exact hv.b.mul a.hc
  obtain ⟨e,he,hx⟩ := hx
  obtain ⟨f,hf,u,hu,h⟩ := hx.tail
  apply B.cancel he
  rw [h]
  exact (hy'.mul hf).add hu.b

/-- Elementary form of Nakayama's argument, removing one generator at a time. -/
theorem B.vanish (hl : ∀ v ∈ z, a.Low z v) (hx : a.B z x) : x = 0 := by
  induction z with
  | nil =>
    obtain ⟨c,hc,hy⟩ := hx
    apply a.regular hc
    generalize c*x = w at *
    induction hy with
    | mem hv => simp at hv
    | zero => rfl
    | add _ _ h k => rw [h,k,add_zero]
    | mul _ _ h => rw [h,mul_zero]
  | cons y z ih =>
    have hy := hl y (by simp)
    exact ih (fun v hv => B.drop hy (hl v (List.mem_cons_of_mem _ hv))) (B.drop hy hx)

end Scale
end QS.Meridian.High
