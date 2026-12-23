module

public import QS.Lib.ClockCurveExclusionExact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Two consecutive integral terms at a logarithmic pole.
The omitted part can have arbitrary rational exponents. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock

noncomputable section

def Jet {u : Curve} (w : EndPlace u) (x : Ser) (a b : ℂ) :=
  w.small ((x-c a)*u.k-c b)

namespace Jet

variable {u : Curve} {w : EndPlace u} {x y : Ser} {a b d e : ℂ}

theorem first (h : Jet w x a b) (hk : w.o u.k < 0) : w.small (x-c a) := by
  have hr := w.reg.add_mem (Place.small.regular h) (w.const b)
  rw [sub_add_cancel] at hr
  simpa only [mul_comm (x-c a),inv_mul_cancel_left₀ u.nk] using (w.small_inv hk).mul hr

theorem regular (h : Jet w x a b) (hk : w.o u.k < 0) : x ∈ w.reg := by
  simpa only [sub_add_cancel] using w.reg.add_mem (h.first hk).regular (w.const a)

theorem coeffs (h : Jet w 0 a b) (hk : w.o u.k < 0) : a = 0 ∧ b = 0 := by
  have he := h.first hk
  rw [zero_sub,← map_neg] at he
  have h₀ := neg_eq_zero.mp he.const_zero
  rw [Jet,h₀,map_zero,sub_zero,zero_mul,zero_sub,← map_neg] at h
  exact ⟨h₀,neg_eq_zero.mp (Place.small.const_zero h)⟩

theorem const (w : EndPlace u) (a : ℂ) : Jet w (c a) a 0 := by
  rw [Jet,sub_self,zero_mul,map_zero,sub_zero]
  exact Or.inl rfl

theorem add (h : Jet w x a b) (l : Jet w y d e) : Jet w (x+y) (a+d) (b+e) := by
  unfold Jet at *
  convert h.add l using 1
  rw [map_add,map_add]
  ring

theorem mul (hk : w.o u.k < 0) (h : Jet w x a b) (l : Jet w y d e) :
    Jet w (x*y) (a*d) (a*e+b*d) := by
  have hr := (h.first hk).mul (w.const e)
  have hx := h.regular hk
  unfold Jet at *
  convert ((h.mul (w.const d)).add (l.mul hx)).add hr using 1
  rw [map_mul,map_add,map_mul,map_mul]
  ring

theorem step (h : Jet w x a b) (hk : w.o u.k < 0) : Jet w (x*u.k⁻¹) 0 a := by
  rw [Jet,map_zero,sub_zero,mul_assoc,inv_mul_cancel₀ u.nk,mul_one]
  exact h.first hk

end Jet

namespace Slice

def scale (u : Curve) (s : ℤ) (x : Ser) := x*u.k^(-s)

variable {u : Curve} {w : EndPlace u} {x y : Ser} {s t : ℤ} {a b d e : ℂ}

theorem product (u : Curve) (s t : ℤ) (x y : Ser) :
    scale u (s+t) (x*y) = scale u s x * scale u t y := by
  rw [scale,scale,scale,neg_add,zpow_add₀ u.nk]
  ring

theorem next (u : Curve) (s : ℤ) (x : Ser) :
    scale u (s+1) x = scale u s x * u.k⁻¹ := by
  rw [scale,scale,neg_add,zpow_add₀ u.nk,zpow_neg u.k 1,zpow_one,mul_assoc]

theorem pow (hk : w.o u.k < 0) (hx : Jet w (scale u s x) a b) (n : ℕ) :
    ∃ c d, Jet w (scale u (n*s) (x^n)) c d := by
  induction n with
  | zero =>
    refine ⟨1,0,?_⟩
    simpa only [scale,Nat.cast_zero,zero_mul,neg_zero,zpow_zero,pow_zero,mul_one,map_one]
      using Jet.const w 1
  | succ n ih =>
    obtain ⟨c,d,h⟩ := ih
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,product]
    exact ⟨_,_,h.mul hk hx⟩

end Slice

end

end QS.ClockCurve.Curve
