module

public import QS.Lib.ClockCurveExclusionLeadingEnd
public import QS.Lib.ClockCurveExclusionOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At a pole of k, record three successive coefficients in 1/k.
Only little-o control of the last remainder is required. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {x y : Ser} {a b d e f g : ℂ}

def Two (w : EndPlace u) (x : Ser) (a b d : ℂ) :=
  Jet w ((x-c a)*u.k) b d

theorem Jet.D₁ {s : ℂ} (h : Jet w x a b) (hx : x ∈ u.E)
    (hp : AtValue w u.P s) : Jet w (derivative ℂ x) 0 (-s*b) := by
  have hh : AtValue w ((x-c a)*u.k) b := h
  have hd := hh.D (mul_mem (sub_mem hx (C_mem _ _)) u.state.1)
  rw [derivative_mul,map_sub,derivative_C,sub_zero,
    show derivative ℂ u.k = u.P*u.k by rw [P,div_mul_cancel₀ _ u.nk]] at hd
  have hv := hp.mul hh
  rw [Jet,map_zero,sub_zero]
  unfold AtValue at hd hv
  convert hd.sub hv using 1
  rw [map_zero,neg_mul,map_neg]
  ring

theorem Jet.sub₁ (h : Jet w x a b) (l : Jet w y d e) :
    Jet w (x-y) (a-d) (b-e) := by
  unfold Jet at *
  convert h.sub l using 1
  rw [map_sub,map_sub]
  ring

namespace Two

theorem const (w : EndPlace u) (a : ℂ) : Two w (c a) a 0 0 := by
  rw [Two,sub_self,zero_mul]
  simpa only [map_zero] using Jet.const w 0

theorem low (h : Two w x a b d) (hk : w.o u.k < 0) : Jet w x a b :=
  Jet.first h hk

theorem add (h : Two w x a b d) (l : Two w y e f g) :
    Two w (x+y) (a+e) (b+f) (d+g) := by
  unfold Two at *
  convert h.add l using 1
  rw [map_add]
  ring

theorem sub (h : Two w x a b d) (l : Two w y e f g) :
    Two w (x-y) (a-e) (b-f) (d-g) := by
  unfold Two at *
  convert h.sub₁ l using 1
  rw [map_sub]
  ring

theorem mul (hk : w.o u.k < 0) (h : Two w x a b d) (l : Two w y e f g) :
    Two w (x*y) (a*e) (a*f+b*e) (a*g+b*f+d*e) := by
  have hl := l.low hk
  unfold Two at *
  convert ((Jet.const w a).mul hk l).add (h.mul hk hl) using 1 <;>
    first | (rw [map_mul]; ring) | ring

theorem step (hk : w.o u.k < 0) (h : Two w x a b d) : Two w (x*u.k⁻¹) 0 a b := by
  rw [Two,map_zero,sub_zero,mul_assoc,inv_mul_cancel₀ u.nk,mul_one]
  exact h.low hk

theorem coeff (hk : w.o u.k < 0) (h : Two w 0 a b d) : d = 0 := by
  obtain ⟨ha,_⟩ := (h.low hk).coeffs hk
  rw [Two,ha,map_zero,sub_zero,zero_mul] at h
  exact (Jet.coeffs h hk).2

theorem D (h : Two w x a b d) (hx : x ∈ u.E) (hk : w.o u.k < 0)
    (hp : Jet w u.P e f) :
    Two w (derivative ℂ x) 0 (-e*b) (-2*e*d-f*b) := by
  have hh := Jet.D₁ h (mul_mem (sub_mem hx (C_mem _ _)) u.state.1) (hp.first hk)
  rw [derivative_mul,map_sub,derivative_C,sub_zero,
    show derivative ℂ u.k = u.P*u.k by rw [P,div_mul_cancel₀ _ u.nk]] at hh
  rw [Two,map_zero,sub_zero]
  convert hh.sub₁ (hp.mul hk h) using 1 <;> ring

theorem DY (h : Two w (x/u.k) a b d) (hx : x ∈ u.E) (hk : w.o u.k < 0)
    (hp : Two w u.P e f g) :
    Two w (derivative ℂ x/u.k) (e*a) (f*a) (g*a-e*d) := by
  convert (h.D (div_mem hx u.state.1) hk (hp.low hk)).add (hp.mul hk h) using 1
  · rw [div_eq_mul_inv,div_eq_mul_inv,derivative_mul,derivative_inv u.nk,P]
    have hn := u.nk
    field_simp
    ring
  all_goals ring

theorem pick (w : EndPlace u) (hx : x ∈ u.E)
    (hh : ((x-c a)*u.k-c b)*u.k ∈ w.reg) : ∃ d, Two w x a b d :=
  w.residue (u.mem_E.mp (mul_mem (sub_mem (mul_mem (sub_mem hx (C_mem _ _))
    u.state.1) (C_mem _ _)) u.state.1)) hh u.nz w.pole.ne

end Two

end

end QS.ClockCurve.Curve
