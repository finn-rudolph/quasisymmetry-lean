module

public import QS.Lib.IndependentClockExclusionSymbol
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Reduction of the last F group to the binary quartic K. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

noncomputable section

def K (p h : Ser) := 480*p^4 - 1680*p^3*h + 3548*p^2*h^2 - 3529*p*h^3 + 1688*h^4

def P₂ (p h : Ser) :=
  4*(2*p*P p h) - 6*(P p h*h+p*H p h) + 8*(2*h*H p h)

def H₂ (p h : Ser) := 2*(P p h*h+p*H p h) - 2*(2*h*H p h)

def P₃ (p h : Ser) :=
  4*(2*P p h*P p h+2*p*P₂ p h) -
  6*(P₂ p h*h+P p h*H p h+(P p h*H p h+p*H₂ p h)) +
  8*(2*H p h*H p h+2*h*H₂ p h)

def J (p h : Ser) := H p h + h^2
def J₂ (p h : Ser) := H₂ p h + 2*h*H p h

variable {w : Window}

theorem Good.speed₂ (h : w.Good) :
    w.Symbol 2 (P w.u.p w.u.h) (P₂ w.u.p w.u.h) := by
  have p := h.pSymbol
  have b := h.hSymbol
  convert ((p.sqr.num 4).sub ((p.mul b).num 6)).add (b.sqr.num 8) using 1
  · unfold P
    ring
  rfl

theorem Good.spin₂ (h : w.Good) :
    w.Symbol 2 (H w.u.p w.u.h) (H₂ w.u.p w.u.h) := by
  have p := h.pSymbol
  have b := h.hSymbol
  convert ((p.mul b).num 2).sub (b.sqr.num 2) using 1
  · unfold H
    ring
  rfl

theorem Good.speed₃ (h : w.Good) :
    w.Symbol 3 (P₂ w.u.p w.u.h) (P₃ w.u.p w.u.h) := by
  have p := h.pSymbol
  have b := h.hSymbol
  have d := h.speed₂
  have e := h.spin₂
  exact ((((p.num 2).mul d).num 4).sub (((d.mul b).add (p.mul e)).num 6)).add
    (((b.num 2).mul e).num 8)

theorem Good.jetJ (h : w.Good) : w.Match 2 w.u.j (J w.u.p w.u.h) := by
  have e := h.hSymbol.actual.add (Match.refl h.hSymbol.bound).sqr
  rw [w.u.dh,sub_add_cancel] at e
  exact e

theorem Good.jetL (h : w.Good) :
    w.Match 3 w.u.l (J₂ w.u.p w.u.h+w.u.h*J w.u.p w.u.h) := by
  rw [w.u.dl h.fast.ne]
  exact (h.jetJ.next (h.spin₂.add h.hSymbol.sqr)).add ((Match.refl h.hSymbol.bound).mul h.jetJ)

theorem Good.quartic (h : w.Good) : w.Match 4 (Window.tail w.u) (2*K w.u.p w.u.h) := by
  have p := Match.refl h.pSymbol.bound
  have b := Match.refl h.hSymbol.bound
  have x : w.Match 1 w.u.x 0 := Match.of_small (by simpa using h.xsmall)
  have t := h.pSymbol.actual
  have r := t.next h.speed₂
  have f := r.next h.speed₃
  have a := ((x.sqr.mul p.sqr).num 5).neg
  have a := a.sub (((x.sqr.mul p).mul b).num 5)
  have a := a.add ((x.sqr.mul t).num 5)
  have a := a.sub (((x.mul p.sqr).mul b).num 7)
  have a := a.sub (((x.mul p).mul t).num 6)
  have a := a.sub (((x.mul p).mul h.jetJ).num 5)
  have a := a.add ((x.mul r).num 5)
  have a := a.sub ((p.sqr.mul h.jetJ).num 4)
  have a := a.sub (((p.mul t).mul b).num 4)
  have a := a.add ((p.mul r).num 4)
  have a := a.sub ((p.mul h.jetL).num 2)
  have a := a.add (t.sqr.num 4)
  have a := a.sub ((t.mul h.jetJ).num 2)
  have a := a.add ((r.mul b).num 2)
  have a := a.add (f.num 2)
  convert a using 1
  · unfold Window.tail Site.pppp Site.ppp Site.pp
    ring
  unfold K J₂ J P₃ P₂ H₂ H P
  ring

def weight (w : Window) := max w.m (4*w.s - 2*(2+w.m))

theorem Good.residual (h : w.Good) :
    w.Small (-10*w.u.W - 13*(w.u.x*w.u.h) + 2*K w.u.p w.u.h*w.u.w) w.weight := by
  have hl : w.m ≤ w.weight := le_max_left _ _
  have hu : 4*w.s - 2*(2+w.m) ≤ w.weight := le_max_right _ _
  have hx := (h.xsmall.mul h.tilt).mono (show w.s+(w.m-w.s) ≤ w.weight by linarith)
  have he := (h.quartic.error.mul h.wg).mono
    (show (↑(4:ℕ):ℚ)*w.s + -2*(2+w.m) ≤ w.weight by push_cast; linarith)
  convert ((h.errors.2.2.mono hl).add (hx.num 5)).sub he using 1
  unfold Site.eF Window.tail
  ring

end
end QS.ClockExclusion.Window
