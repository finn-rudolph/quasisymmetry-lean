module

public import QS.Lib.ClockEndBalanceProjection
public import QS.Lib.ClockCurveExclusionBelow
public import QS.Lib.ClockCurveExclusionLeadingEnd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Three coefficients at a pole

Use a Fraction below order one for the first variation, and a projection
at twice its order for the quadratic variation. The first coefficient
must be the leading change. The second need not be the next change.
-/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u}

structure Square (w : EndPlace u) where
  f : Fraction w
  early : w.o f.e < -w.o u.k
  l : w.Projection (f.e^2)

namespace Square

variable (s : Square w)

def Has (x : Ser) (a b d : ℂ) := s.f.Has x a b ∧ s.l.coeff x = d

theorem rate : EndPlace.rate u (w.index (s.f.e^2)) = 2*s.f.speed := by
  rw [EndPlace.rate,Fraction.speed,Fraction.order,EndPlace.index,EndPlace.index,
    w.law.pow s.f.nz]
  push_cast
  ring

theorem freq (hk : w.o u.k = w.o u.z) : 2*s.f.speed ≠ 0 :=
  mul_ne_zero two_ne_zero (s.f.speed_ne hk)

theorem coeff_c (hk : w.o u.k = w.o u.z) (a : ℂ) : s.l.coeff (c a) = 0 := by
  have hh := s.l.D (C_mem u.E a)
  rw [derivative_C,map_zero,s.rate] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (s.freq hk)

theorem const (hk : w.o u.k = w.o u.z) (a : ℂ) : s.Has (c a) a 0 0 :=
  ⟨s.f.const a,s.coeff_c hk a⟩

theorem first {x : Ser} {a b : ℂ} (h : s.f.Has x a b) :
    AtValue w ((x-c a)/s.f.e) b := by
  obtain ⟨l,j,hl⟩ := h
  have hs : w.small (u.k⁻¹/s.f.e) := by
    right
    rw [w.law.div (inv_ne_zero u.nk) s.f.nz,w.law.inv u.nk]
    exact sub_pos.mpr s.early
  have hh := hs.mul (w.reg.add_mem (w.const l) (w.reg.mul_mem (w.const j) s.f.skip_small.regular))
  unfold AtValue
  convert hl.add hh using 1
  have hk := u.nk
  have hn := s.f.nz
  field_simp
  ring

theorem cross {x y : Ser} {a b d r : ℂ} (h : s.f.Has x a b) (g : s.f.Has y d r) :
    s.l.coeff ((x-c a)*(y-c d)) = b*r := by
  have hh := (s.first h).mul (s.first g)
  rw [div_mul_div_comm,← pow_two] at hh
  exact s.l.residue (pow_ne_zero _ s.f.nz) hh

variable {s} {x y : Ser} {a b d j m r : ℂ}

theorem Has.add (h : s.Has x a b d) (g : s.Has y j m r) :
    s.Has (x+y) (a+j) (b+m) (d+r) :=
  ⟨h.1.add g.1,by rw [map_add,h.2,g.2]⟩

theorem Has.mul (hk : w.o u.k = w.o u.z) (h : s.Has x a b d) (g : s.Has y j m r) :
    s.Has (x*y) (a*j) (a*m+b*j) (a*r+b*m+d*j) := by
  refine ⟨h.1.mul g.1,?_⟩
  have hh := s.cross h.1 g.1
  rw [show (x-c a)*(y-c j) = x*y-c a*y-c j*x+c (a*j) by rw [map_mul]; ring,
    map_add,map_sub,map_sub,s.l.mul_c,s.l.mul_c,s.coeff_c hk,h.2,g.2] at hh
  linear_combination hh

theorem Has.D (h : s.Has x a b d) (hx : x ∈ u.E)
    (hp : s.f.Has u.P (Complex.I*u.n) r) :
    s.Has (derivative ℂ x) 0 (s.f.speed*b) (2*s.f.speed*d) :=
  ⟨h.1.D hx hp,by rw [s.l.D hx,s.rate,h.2]⟩

theorem Has.next (hk : w.o u.k = w.o u.z) (h : s.Has (x/u.k) a b d) (hx : x ∈ u.E)
    (hp : s.Has u.P (Complex.I*u.n) j m) :
    s.Has (derivative ℂ x/u.k) (Complex.I*u.n*a)
      ((Complex.I*u.n+s.f.speed)*b+j*a)
      ((Complex.I*u.n+2*s.f.speed)*d+j*b+m*a) := by
  convert (h.D (div_mem hx u.state.1) hp.1).add (hp.mul hk h) using 1
  · rw [div_eq_mul_inv,div_eq_mul_inv,derivative_mul,derivative_inv u.nk,P]
    have hn := u.nk
    field_simp
    ring
  all_goals ring

theorem inv (s : Square w) (hf : s.f.order = 3/5)
    (hp : s.f.Has u.P (Complex.I*u.n) j) : s.Has u.k⁻¹ 0 0 0 := by
  have hi : s.f.Has u.k⁻¹ 0 0 := by
    refine s.f.raw (b := 1) (Or.inl ?_)
    simp only [map_zero,sub_zero,map_one,one_div,sub_self,zero_div]
  have he := s.cross hp hi
  rw [map_zero,sub_zero,sub_mul,map_sub,s.l.mul_c,mul_zero] at he
  have hd := s.l.D (inv_mem u.state.1)
  rw [s.rate,show derivative ℂ u.k⁻¹ = -(u.P*u.k⁻¹) by
    rw [derivative_inv u.nk,P]; have hn := u.nk; field_simp,map_neg] at hd
  refine ⟨hi,?_⟩
  have hn := mul_ne_zero Complex.I_ne_zero u.nn
  apply mul_left_cancel₀ hn
  rw [Fraction.speed,hf] at hd
  push_cast at hd
  linear_combination 5*he+5*hd

theorem Has.step (h : s.Has x a b d) (hk : w.o u.k = w.o u.z)
    (hi : s.Has u.k⁻¹ 0 0 0) : s.Has (x*u.k⁻¹) 0 0 0 := by
  simpa only [mul_zero,add_zero] using h.mul hk hi

end Square

end

end QS.ClockCurve.Curve
