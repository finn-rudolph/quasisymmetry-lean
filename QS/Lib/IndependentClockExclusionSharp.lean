module

public import QS.Lib.IndependentClockExclusionFastErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! At s=m/2 the undifferentiated F comparison suffices. Above
that boundary, x grows at most as m-s even on all the improved jets. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

noncomputable section

variable {w : Window}

theorem Good.tilt (h : w.Good) : w.Grows w.u.x (w.m-w.s) := by
  apply squeeze (B := w.m)
  intro j n
  have hl := mul_nonneg (Nat.cast_nonneg (α := ℚ) j) w.saving_pos.le
  have he := show w.m-w.s ≤ w.m by linarith [w.pos]
  have h₀ : w.Cap (j*w.saving) 0 w.u.x (w.m-w.s) w.m :=
    .zero he (h.fast.tilt.mono (by linarith [w.le]))
  induction n with
  | zero => exact h₀
  | succ n ih =>
    apply h₀.succ
    rw [w.u.dtilt,sq,sub_add_cancel]
    have ht : w.m ≤ w.m+w.m := by linarith [w.pos,w.le]
    exact ((Cap.times hl ih (h.gain h.improve j n).x (by linarith) le_rfl ht).add
      ((h.lower.cap _ _).mono h.fast.pos.le (by linarith [h.fast.pos]) ht)).add
      (((h.W.num 2).cap _ _).mono le_rfl ht ht)

theorem Good.wg (h : w.Good) : w.Grows w.u.w (-2*(2+w.m)) :=
  (h.growth.2.2.2.2.pow 2).mono (by push_cast; linarith)

theorem Good.wo (h : w.Good) : w.u.o w.u.w = 2*(2+w.m) := by
  rw [Site.w,w.u.ho.pow (inv_ne_zero h.fast.ne),w.u.ho.inv h.fast.ne,h.fast.order]
  push_cast
  ring

theorem Good.Wo (h : w.Good) : w.u.o w.u.W = -w.m := by
  rw [w.u.w_ord h.fast.ne,h.fast.order]
  ring

theorem Good.j (h : w.Good) : w.Grows w.u.j (2*w.s) := by
  have hh := h.derivatives.2
  have he := hh.deriv.add ((hh.pow 2).mono (by push_cast; linarith))
  rw [w.u.dh,sub_add_cancel] at he
  exact he.mono (by linarith)

theorem Good.l (h : w.Good) : w.Grows w.u.l (3*w.s) := by
  rw [w.u.dl h.fast.ne]
  exact (h.j.deriv.mono (by linarith)).add ((h.derivatives.2.mul h.j).mono (by linarith))

def tail (u : Site) :=
  -5*(u.x^2*u.p^2) - 5*(u.x^2*u.p*u.h) + 5*(u.x^2*u.pp)
    - 7*(u.x*u.p^2*u.h) - 6*(u.x*u.p*u.pp) - 5*(u.x*u.p*u.j) + 5*(u.x*u.ppp)
    - 4*(u.p^2*u.j) - 4*(u.p*u.pp*u.h) + 4*(u.p*u.ppp) - 2*(u.p*u.l)
    + 4*u.pp^2 - 2*(u.pp*u.j) + 2*(u.ppp*u.h) + 2*u.pppp

theorem Good.tail (h : w.Good) : w.Grows (Window.tail w.u) (4*w.s) := by
  obtain ⟨p,b⟩ := h.derivatives
  have x := h.growth.1
  have t := p.deriv
  have r := t.deriv
  have f := r.deriv
  have e : w.Grows (-5*(w.u.x^2*w.u.p^2)) (4*w.s) :=
    (((x.pow 2).mul (p.pow 2)).scalar (neg_mem (ofNat_mem _ 5))).mono (by push_cast; linarith)
  unfold Window.tail
  have a := e.sub ((((x.pow 2).mul p).mul b).num 5 |>.mono (by push_cast; linarith))
  have a := a.add (((x.pow 2).mul t).num 5 |>.mono (by push_cast; linarith))
  have a := a.sub (((x.mul (p.pow 2)).mul b).num 7 |>.mono (by push_cast; linarith))
  have a := a.sub (((x.mul p).mul t).num 6 |>.mono (by linarith))
  have a := a.sub (((x.mul p).mul h.j).num 5 |>.mono (by linarith))
  have a := a.add ((x.mul r).num 5 |>.mono (by linarith))
  have a := a.sub (((p.pow 2).mul h.j).num 4 |>.mono (by push_cast; linarith))
  have a := a.sub (((p.mul t).mul b).num 4 |>.mono (by linarith))
  have a := a.add ((p.mul r).num 4 |>.mono (by linarith))
  have a := a.sub ((p.mul h.l).num 2 |>.mono (by linarith))
  have a := a.add ((t.pow 2).num 4 |>.mono (by push_cast; linarith))
  have a := a.sub ((t.mul h.j).num 2 |>.mono (by linarith))
  have a := a.add ((r.mul b).num 2 |>.mono (by linarith))
  exact a.add ((f.num 2).mono (by linarith))

end
end QS.ClockExclusion.Window
