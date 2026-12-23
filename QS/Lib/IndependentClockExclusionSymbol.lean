module

public import QS.Lib.IndependentClockExclusionStrict
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Homogeneous leading jet comparisons. The degree counts units of
the improved rate s. An approximation includes all differentiated
versions, so that one can differentiate a leading equation. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

noncomputable section

structure Match (w : Window) (d : ℕ) (f g : Ser) : Prop where
  bound : w.Grows f (d*w.s)
  error : w.Small (f-g) (d*w.s)

structure Symbol (w : Window) (d : ℕ) (f g : Ser) : Prop where
  bound : w.Grows f (d*w.s)
  error : w.Small (derivative ℂ f-g) ((d+1:ℕ)*w.s)

variable {w : Window} {d e : ℕ} {f g y z : Ser}

namespace Match

theorem right (h : w.Match d f g) : w.Grows g (d*w.s) := by
  have hh := h.bound.sub h.error.weak
  rwa [sub_sub_cancel] at hh

theorem refl (h : w.Grows y (d*w.s)) : w.Match d y y :=
  ⟨h,by rw [sub_self]; exact Small.zero _ _⟩

theorem of_small (h : w.Small y (d*w.s)) : w.Match d y 0 :=
  ⟨h.weak,by rwa [sub_zero]⟩

theorem add (h : w.Match d f g) (k : w.Match d y z) : w.Match d (f+y) (g+z) := by
  refine ⟨h.bound.add k.bound,?_⟩
  convert h.error.add k.error using 1
  ring

theorem sub (h : w.Match d f g) (k : w.Match d y z) : w.Match d (f-y) (g-z) := by
  refine ⟨h.bound.sub k.bound,?_⟩
  convert h.error.sub k.error using 1
  ring

theorem mul (h : w.Match d f g) (k : w.Match e y z) : w.Match (d+e) (f*y) (g*z) := by
  refine ⟨(h.bound.mul k.bound).mono (by push_cast; linarith),?_⟩
  have he := (k.error.mul h.right).mono
    (show (e:ℚ)*w.s+d*w.s ≤ d*w.s+e*w.s by linarith)
  convert (h.error.mul k.bound).add he using 1 <;> push_cast <;> ring

theorem num (h : w.Match d f g) (i : ℕ) [i.AtLeastTwo] :
    w.Match d ((OfNat.ofNat i:Ser)*f) ((OfNat.ofNat i:Ser)*g) := by
  refine ⟨h.bound.num i,?_⟩
  rw [← mul_sub]
  exact h.error.num i

theorem neg (h : w.Match d f g) : w.Match d (-f) (-g) := by
  refine ⟨h.bound.neg,?_⟩
  convert h.error.neg using 1
  ring

theorem sqr (h : w.Match d f g) : w.Match (d+d) (f^2) (g^2) := by
  rw [sq,sq]; exact h.mul h

theorem next (h : w.Match d f g) (k : w.Symbol d g z) :
    w.Match (d+1) (derivative ℂ f) z := by
  refine ⟨h.bound.deriv.mono (by push_cast; linarith),?_⟩
  have hh := h.error.deriv.mono (show (d:ℚ)*w.s+w.s ≤ (↑(d+1:ℕ):ℚ)*w.s by push_cast; linarith)
  rw [map_sub] at hh
  convert hh.add k.error using 1
  ring

end Match

namespace Symbol

theorem actual (h : w.Symbol d f g) : w.Match (d+1) (derivative ℂ f) g :=
  ⟨h.bound.deriv.mono (by push_cast; linarith),h.error⟩

theorem add (h : w.Symbol d f g) (k : w.Symbol d y z) : w.Symbol d (f+y) (g+z) := by
  refine ⟨h.bound.add k.bound,?_⟩
  rw [map_add]; exact (h.actual.add k.actual).error

theorem sub (h : w.Symbol d f g) (k : w.Symbol d y z) : w.Symbol d (f-y) (g-z) := by
  refine ⟨h.bound.sub k.bound,?_⟩
  rw [map_sub]; exact (h.actual.sub k.actual).error

theorem mul (h : w.Symbol d f g) (k : w.Symbol e y z) :
    w.Symbol (d+e) (f*y) (g*y+f*z) := by
  refine ⟨(h.bound.mul k.bound).mono (by push_cast; linarith),?_⟩
  rw [derivative_mul]
  have ha := h.actual.mul (Match.refl k.bound)
  have hb := (Match.refl h.bound).mul k.actual
  rw [show d+1+e = d+e+1 by omega] at ha
  exact (ha.add hb).error

theorem num (h : w.Symbol d f g) (i : ℕ) [i.AtLeastTwo] :
    w.Symbol d ((OfNat.ofNat i:Ser)*f) ((OfNat.ofNat i:Ser)*g) := by
  refine ⟨h.bound.num i,?_⟩
  have he : derivative ℂ (OfNat.ofNat i:Ser) = 0 := by
    rw [← map_ofNat c i]; exact derivative_C _
  rw [derivative_mul,he,zero_mul,zero_add]
  exact (h.actual.num i).error

theorem neg (h : w.Symbol d f g) : w.Symbol d (-f) (-g) := by
  refine ⟨h.bound.neg,?_⟩
  rw [map_neg]; exact h.actual.neg.error

theorem sqr (h : w.Symbol d f g) : w.Symbol (d+d) (f^2) (2*f*g) := by
  convert h.mul h using 1 <;> ring

theorem power (h : w.Symbol 1 f g) (i : ℕ) :
    w.Symbol (i+1) (f^(i+1)) (((i:Ser)+1)*f^i*g) := by
  induction i with
  | zero => simpa using h
  | succ i ih => convert ih.mul h using 1 <;> push_cast <;> ring

end Symbol

theorem Good.pSymbol (h : w.Good) : w.Symbol 1 w.u.p (P w.u.p w.u.h) :=
  ⟨by simpa using h.derivatives.1,by simpa using h.Dp⟩

theorem Good.hSymbol (h : w.Good) : w.Symbol 1 w.u.h (H w.u.p w.u.h) :=
  ⟨by simpa using h.derivatives.2,by simpa using h.Dh⟩

end
end QS.ClockExclusion.Window
