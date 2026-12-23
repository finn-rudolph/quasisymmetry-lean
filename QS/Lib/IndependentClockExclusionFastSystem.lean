module

public import QS.Lib.IndependentClockExclusionQuartic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Leading system for the three small factors. Use xh in place of
x, so degeneracy at h=0 will not require dividing by h. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

noncomputable section

variable {w : Window} {z v : Ser} {r : ℚ}

def ell (p b : Ser) := 2*p - 2*b
def a (p b : Ser) := b - 2*p
def b (h : Ser) := -(2*h)
def F (p b : Ser) := p^2 - 2*p*b + 4*b^2

/-- A nonvanishing leading factor with a controlled derivative. -/
structure Factor (w : Window) (r : ℚ) (z : Ser) : Prop where
  bound : w.Grows z r
  ne : z ≠ 0
  order : w.u.o z = -r
  drift : ∃ v, w.Grows v w.s ∧ w.Small (derivative ℂ z-v*z) (r+w.s)

theorem Good.Dw (h : w.Good) : derivative ℂ w.u.w = b w.u.h*w.u.w := by
  rw [Site.w,sq,derivative_mul,derivative_inv h.fast.ne,b,Site.h]
  ring

theorem Good.DW (h : w.Good) :
    w.Small (derivative ℂ w.u.W - a w.u.p w.u.h*w.u.W) (w.m+w.s) := by
  have he : derivative ℂ w.u.W = (a w.u.p w.u.h+2*w.u.x)*w.u.W := by
    have hn : derivative ℂ w.u.n = 0 := derivative_C _
    rw [Site.W,div_eq_mul_inv,derivative_mul,derivative_inv (pow_ne_zero _ w.u.kn),
      derivative_mul,hn,sq,derivative_mul,w.u.dk]
    unfold a Site.h Site.P
    field_simp [w.u.kn,h.fast.ne]
    ring
  rw [he]
  convert (h.xsmall.mul h.W).num 2 using 1 <;> ring

theorem Good.DX (h : w.Good) :
    w.Small (derivative ℂ (w.u.x*w.u.h) -
      (2*w.u.h*w.u.W+ell w.u.p w.u.h*(w.u.x*w.u.h))) (w.m+w.s) := by
  have hx := h.xsmall.mul h.tilt
  have hu := hx.mono (show w.s+(w.m-w.s) ≤ w.m by linarith)
  have hd := ((hu.add (h.lower.small h.fast.pos)).mul h.derivatives.2)
  have hh := (h.Dh.mul h.tilt).mono (show 2*w.s+(w.m-w.s) ≤ w.m+w.s by linarith)
  rw [derivative_mul,w.u.dtilt]
  convert hd.add hh using 1
  unfold H ell
  ring

theorem Good.big_factor (h : w.Good) : w.Factor w.m w.u.W :=
  ⟨h.W,w.u.w_ne h.fast.ne,h.Wo,a w.u.p w.u.h,
    h.derivatives.2.sub (h.derivatives.1.num 2),h.DW⟩

theorem Good.little_factor (h : w.Good) : w.Factor (-2*(2+w.m)) w.u.w :=
  ⟨h.wg,pow_ne_zero _ (inv_ne_zero h.fast.ne),by rw [h.wo]; ring,
    b w.u.h,(h.derivatives.2.num 2).neg,by rw [h.Dw,sub_self]; exact .zero _ _⟩

theorem Good.ell_g (h : w.Good) : w.Grows (ell w.u.p w.u.h) w.s :=
  (h.derivatives.1.num 2).sub (h.derivatives.2.num 2)

theorem Good.Fs (h : w.Good) : w.Symbol 2 (F w.u.p w.u.h)
    (4*ell w.u.p w.u.h * F w.u.p w.u.h) := by
  have p := h.pSymbol
  have v := h.hSymbol
  convert (p.sqr.sub ((p.num 2).mul v)).add (v.sqr.num 4) using 1 <;>
    simp only [F,ell,P,H]
  ring

theorem Good.Fg (h : w.Good) : w.Grows (F w.u.p w.u.h) (2*w.s) := by
  simpa using h.Fs.bound

theorem Good.FE (h : w.Good) :
    w.Small (derivative ℂ (F w.u.p w.u.h) - 4*ell w.u.p w.u.h * F w.u.p w.u.h) (3*w.s) := by
  simpa using h.Fs.error

theorem Factor.next (e : w.Factor r z) (h : w.Good)
    (hn : ¬ Higher w.u.o (F w.u.p w.u.h) (-(2*w.s))) :
    w.Factor (r+2*w.s) (F w.u.p w.u.h*z) := by
  have hf := mt Or.inl hn
  have ho := le_antisymm (le_of_not_gt (mt Or.inr hn)) (h.Fg.ge.resolve_left hf)
  obtain ⟨v,hv,hd⟩ := e.drift
  refine ⟨(h.Fg.mul e.bound).mono (by linarith),mul_ne_zero hf e.ne,?_,
    _,(h.ell_g.num 4).add hv,?_⟩
  · rw [w.u.ho.mul _ _ hf e.ne,ho,e.order]
    ring
  rw [derivative_mul]
  convert ((h.FE.mul e.bound).mono (show 3*w.s+r ≤ r+2*w.s+w.s by linarith)).add
    ((hd.mul h.Fg).mono (by linarith)) using 1
  ring

end
end QS.ClockExclusion.Window
