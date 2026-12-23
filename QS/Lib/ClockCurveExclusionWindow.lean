module

public import QS.Lib.ClockCurveExclusionJet
import Mathlib.Tactic.Ring

/-! Common arithmetic of the integer and fractional coefficient tests.
Only the integer test keeps the previous weight when shifting by 1/k. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice

open ActiveClock

noncomputable section

structure Window (u : Curve) where
  base : EndPlace u
  keep : Bool
  rel : Ser → ℂ → ℂ → Prop
  const : ∀ a, rel (c a) a 0
  add : ∀ {x y a b d e}, rel x a b → rel y d e → rel (x+y) (a+d) (b+e)
  mul : ∀ {x y a b d e}, base.o u.k < 0 → rel x a b → rel y d e → rel (x*y) (a*d) (a*e+b*d)
  step : ∀ {x a b}, base.o u.k < 0 → rel x a b → rel (x*u.k⁻¹) 0 (if keep then a else 0)
  coeffs : ∀ {a b}, base.o u.k < 0 → rel 0 a b → a = 0 ∧ b = 0

variable {u : Curve} {w : Window u} {x : Ser} {s : ℤ} {a b : ℂ}

def standard (w : EndPlace u) : Window u where
  base := w
  keep := true
  rel := Jet w
  const := Jet.const w
  add := Jet.add
  mul := Jet.mul
  step hk h := h.step hk
  coeffs hk h := h.coeffs hk

theorem Window.pow (hk : w.base.o u.k < 0) (hx : w.rel (scale u s x) a b) (n : ℕ) :
    ∃ c d, w.rel (scale u (n*s) (x^n)) c d := by
  induction n with
  | zero =>
    refine ⟨1,0,?_⟩
    simpa only [scale,Nat.cast_zero,zero_mul,neg_zero,zpow_zero,pow_zero,mul_one,map_one]
      using w.const 1
  | succ n ih =>
    obtain ⟨c,d,h⟩ := ih
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,product]
    exact ⟨_,_,w.mul hk h hx⟩


end

end QS.ClockCurve.Curve.Slice
