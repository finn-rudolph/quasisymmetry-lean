module

public import QS.Lib.ClockCurveExclusionMinorRoot
public import QS.Lib.ClockCurveExclusionFractionEnd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! At g=−1/4 the Q and C variations vanish at 3/2.
M and the logarithmic derivative of z/k give cancellation in G+K. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock

variable {u : Curve} {w : EndPlace u} {t r L : ℂ} {f : Fraction w}

theorem Fraction.Has.actual {x : Ser} {a b d : ℂ} (h : f.Has x a d)
    (hs : f.order = 3/2) (ht : -w.o u.k < w.o f.e) (hj : Jet w x a b) :
    w.small ((x-c a-c b/u.k)/f.e-c d) := by
  obtain ⟨l,j,hl⟩ := h
  have ho := eta_order w
  rw [Fraction.order,EndPlace.index,← neg_div,div_eq_iff w.pole.ne] at hs
  have h₀ : f.hidden = 0 := by
    unfold Fraction.hidden
    exact ite_eq_right (fun e => by linarith [e.2])
  rw [h₀,mul_zero,sub_zero] at hl
  have he := w.reg.add_mem hl.regular (w.const d)
  rw [sub_add_cancel] at he
  have hi : w.small (f.e*u.k) := by
    right
    rw [w.law.mul _ _ f.nz u.nk]
    linarith
  have hm : w.small (c (b-l)) := by
    convert (hi.mul he).sub hj using 1
    rw [map_sub]
    have hn := u.nk
    have hh := f.nz
    field_simp
    ring
  rwa [sub_eq_zero.mp hm.const_zero]

theorem Fraction.hide (f : Fraction w) {x : Ser} (h : x ∈ w.reg) :
    w.small (x/(u.k^2*f.e)) := by
  have ht : w.o (u.k^2*f.e) < 0 := by
    rw [w.law.mul _ _ (pow_ne_zero 2 u.nk) f.nz,w.law.pow u.nk]
    norm_num
    linarith [f.bound]
  rw [div_eq_inv_mul]
  exact (w.small_inv ht).mul h

theorem half_coeff {a b d n : ℂ} (hn : n ≠ 0) (ht : t ≠ 0) (hr : r ≠ 0)
    (hg : t^2 = -1/4) (hm : ThirdResponse n t a b (3/2))
    (hz : -Complex.I*n*(3/2)*d+a*(-n/(t*r)) = 0) :
    2*(t^2+1)*n*(t*r)*d + 2*n^2*t*b = 0 := by
  have h₁ : Complex.I*a + 2*n*b*t = 0 := by
    unfold ThirdResponse at hm
    rw [show t^4 = (t^2)^2 by ring,hg] at hm
    linear_combination -2*hm/15
  have h₂ : Complex.I*(3/2)*d*(t*r)+a = 0 := by
    apply mul_left_cancel₀ hn
    convert congrArg (fun x : ℂ => -(t*r)*x) hz using 1
    · field_simp
      ring
    · ring
  rw [hg]
  linear_combination n*h₁ - n*Complex.I*h₂ + 3/2*n*d*(t*r)*Complex.I_sq

theorem Expansion.half (h : Expansion w r L t) (ht : t ≠ 0) (hr : r ≠ 0)
    (hn : ¬IntegralTop w r L) :
    ∃ (f : Fraction w) (b d : ℂ), f.order = 3/2 ∧ d ≠ 0 ∧
      w.small ((u.Y/u.k-c t-c (t^2*(2-L)/u.n)/u.k)/f.e-c b) ∧
      w.small ((u.z/u.k-c (-u.n/(t*r))-c (-L/r)/u.k)/f.e-c d) ∧
      2*(t^2+1)*u.n*(t*r)*d + 2*u.n^2*t*b = 0 := by
  obtain ⟨f,a,b,d,h₀,hp,hy,hz,hm,hne,hs,hs',hq,hM⟩ := h.failure ht hr hn
  obtain ⟨he,hg⟩ := minor_root hs hs' hq hM
  have hc := hp.z_constraint hz
  rw [Fraction.speed,he] at hc
  rw [he] at hm
  push_cast at hc hm
  have hk := half_coeff u.nn ht hr (h.spin.trans hg) hm hc
  refine ⟨f,b,d,he,?_,hy.actual he h₀ h.jet_Y,hz.actual he h₀ (h.z_jet ht hr),hk⟩
  intro hd
  rw [hd,mul_zero,zero_add] at hc hk
  exact hne ⟨(mul_eq_zero.mp hc).resolve_right
    (div_ne_zero (neg_ne_zero.mpr u.nn) (mul_ne_zero ht hr)),
    (mul_eq_zero.mp hk).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero
      (pow_ne_zero 2 u.nn)) ht)⟩

end QS.ClockCurve.Curve

end

/-! The exceptional sum has zero coefficient at order 3/2.
An error of strictly higher order is left for the next test. -/

public section

namespace QS.ClockCurve.Curve.Expansion

open ActiveClock

variable {u : Curve} {w : EndPlace u} {r L t : ℂ} (h : Expansion w r L t)
include h

theorem K_linear (ht : t ≠ 0) (hr : r ≠ 0) :
    u.scaledK-u.topK r L-
      c (2*u.n*(t*r))*((u.z/u.k-c (-u.n/(t*r))-c (-L/r)/u.k)*u.k^2) ∈ w.reg := by
  have hh := w.reg.mul_mem (w.reg.mul_mem (ofNat_mem w.reg 2) h.curvature.regular) h.regspeed
  convert w.reg.sub_mem (w.reg.pow_mem h.regspeed 2) hh using 1
  simp only [topK,scaledK,← h.spin,map_mul,map_neg,map_div₀,map_pow,map_ofNat]
  have hn := u.nk
  have h₁ := (map_ne_zero c).mpr ht
  have h₂ := (map_ne_zero c).mpr hr
  field_simp
  ring

theorem G_linear :
    u.scaledG-u.topG r L-c u.g*(u.scaledK-u.topK r L)-
      c (2*u.n^2*t)*((u.Y/u.k-c t-c (t^2*(2-L)/u.n)/u.k)*u.k^2) ∈ w.reg := by
  have hp := h.jet_p.regular h.hk
  have hy := h.jet_Y.bound
  rw [sub_mul,div_mul_cancel₀ _ u.nk] at hy
  have hh := w.reg.mul_mem (w.const (2*t^3*(2-L))) h.regspeed
  convert w.reg.add_mem (w.reg.mul_mem (w.const (u.n^2))
    (w.reg.add_mem (w.reg.pow_mem hp 2) (w.reg.pow_mem hy 2))) hh using 1
  simp only [scaledG,G,scaledK,topK,topG,← h.spin,map_mul,map_div₀,map_ofNat,
    map_pow,map_sub,map_one]
  have hn := u.nk
  have hn' := u.cn
  field_simp
  ring

theorem sum_linear (ht : t ≠ 0) (hr : r ≠ 0) :
    u.H (-1) 0 - u.Principal (-1) 0 r L -
      (c (2*(t^2+1)*u.n*(t*r))*(u.z/u.k-c (-u.n/(t*r))-c (-L/r)/u.k) +
       c (2*u.n^2*t)*(u.Y/u.k-c t-c (t^2*(2-L)/u.n)/u.k))*u.k^2 ∈ w.reg := by
  convert w.reg.add_mem h.G_linear
    (w.reg.mul_mem (w.const (u.g+1)) (h.K_linear ht hr)) using 1
  simp only [H,Principal,leadingH,nextH,scaledK,scaledG,topK,topG,K,← h.spin,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_zero,map_mul,map_add,map_pow,
    map_sub,map_ofNat,map_neg,map_one,map_zero]
  ring

theorem sum_half (ht : t ≠ 0) (hr : r ≠ 0) (hn : ¬ IntegralTop w r L) :
    ∃ f : Fraction w, f.order = 3/2 ∧
      w.small ((u.H (-1) 0-u.Principal (-1) 0 r L)/(u.k^2*f.e)) := by
  obtain ⟨f,b,d,hf,_,hy,hz,he⟩ := h.half ht hr hn
  refine ⟨f,hf,?_⟩
  have hh := (hz.mul (w.const (2*(t^2+1)*u.n*(t*r)))).add
    (hy.mul (w.const (2*u.n^2*t)))
  have hx := congrArg c he
  rw [map_add,map_mul c _ d,map_mul c _ b,map_zero] at hx
  convert (f.hide (h.sum_linear ht hr)).add hh using 1
  rw [sub_div (u.H (-1) 0-u.Principal (-1) 0 r L),show ∀ a : Ser, a*u.k^2/(u.k^2*f.e) = a/f.e by
    intro a
    have hk := u.nk
    field_simp]
  linear_combination hx

end QS.ClockCurve.Curve.Expansion
