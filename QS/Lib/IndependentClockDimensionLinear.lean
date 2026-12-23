module

public import QS.Lib.IndependentClockDimensionProbe
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Observability of the triangular normal equations. Differentiate
the row and eliminate the first column. The leading values at curvature
infinity guarantee a unit pivot in each of four successive steps. -/

@[expose] public section

namespace QS.IndependentClock.Direction

open AtPole

variable {K : Type*} [CommRing K]

structure Triangular (D : Derivation ℤ K K) (ρ g i j k n d f s q l a z m : K) : Prop where
  dq : 2*D q = -ρ*q+g*l+i*a+j*z+k*m
  dl : 2*D l = -ρ*l+z+n*m
  da : 2*D a = (d-ρ)*a+f*m
  dz : 2*D z = (-4-ρ)*z+s*m
  dm : 2*D m = (-8-ρ)*m

structure Limit (o : K → ℚ → Prop) (T : ℚ) (g i j k n d f s : K) : Prop where
  sq : T^2 = 1
  hg : At o g (8*T)
  hi : At o i 0
  hj : At o j (3*T)
  hk : At o k (-27)
  hn : At o n T
  hd : At o d 4
  hf : At o f 3
  hs : At o s (12*T)

namespace Triangular

variable {o : K → ℚ → Prop} {T : ℚ} {D : Derivation ℤ K K}
  {ρ g i j k n d f s q l a z m x y u v w : K}
  (p : Triangular D ρ g i j k n d f s q l a z m)
  (h : Probe D o) (b : Limit o T g i j k n d f s)

include p

theorem first {r : K} (hlog : r*x = D x) (hr : x*q+y*l+u*a+v*z+w*m = 0) :
    (2*D y+x*g-2*r*y)*l+(2*D u+x*i+(d-2*r)*u)*a+
    (2*D v+x*j+y+(-4-2*r)*v)*z+
    (2*D w+x*k+y*n+u*f+v*s+(-8-2*r)*w)*m = 0 := by
  have hh := congrArg D hr
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_zero] at hh
  linear_combination 2*hh-x*p.dq-y*p.dl-u*p.da-v*p.dz-w*p.dm+
    (ρ-2*r)*hr+2*q*hlog

theorem second {r : K} (hlog : r*y = D y) (hr : y*l+u*a+v*z+w*m = 0) :
    (2*D u+(d-2*r)*u)*a+(2*D v+y+(-4-2*r)*v)*z+
    (2*D w+y*n+u*f+v*s+(-8-2*r)*w)*m = 0 := by
  have hh := congrArg D hr
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_zero] at hh
  linear_combination 2*hh-y*p.dl-u*p.da-v*p.dz-w*p.dm+
    (ρ-2*r)*hr+2*l*hlog

theorem third {r : K} (hlog : r*u = D u) (hr : u*a+v*z+w*m = 0) :
    (2*D v+(-4-d-2*r)*v)*z+
    (2*D w+u*f+v*s+(-8-d-2*r)*w)*m = 0 := by
  have hh := congrArg D hr
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_zero] at hh
  linear_combination 2*hh-u*p.da-v*p.dz-w*p.dm+
    (ρ-d-2*r)*hr+2*a*hlog

theorem fourth {r : K} (hlog : r*v = D v) (hr : v*z+w*m = 0) :
    (2*D w+v*s+(-4-2*r)*w)*m = 0 := by
  have hh := congrArg D hr
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_zero] at hh
  linear_combination 2*hh-v*p.dz-w*p.dm+(ρ+4-2*r)*hr+2*z*hlog

include b h

theorem two (hv : At o v (-1536*T)) (hw : At o w 13824)
    (hr : v*z+w*m = 0) : z = 0 ∧ m = 0 := by
  have hn : -1536*T ≠ 0 := by
    intro he
    have hT := (mul_eq_zero.mp he).resolve_left (by norm_num)
    have ht := b.sq
    rw [hT] at ht
    norm_num at ht
  obtain ⟨r,hlog,he⟩ := h.log hv hn
  have hu := (h.num 2).mul h he
  have hh := (((h.num 2).mul h (hw.euler h)).add h (hv.mul h b.hs)).add h
    ((((h.num 4).neg h).sub h hu).mul h hw)
  have hm := hh.cancel h (by
    intro he'
    have hf : (73728:ℚ) = 0 := by linear_combination -he'-18432*b.sq
    norm_num at hf) (p.fourth hlog hr)
  rw [hm,mul_zero,add_zero] at hr
  exact ⟨hv.cancel h hn hr,hm⟩

theorem three (hu : At o u 512) (hv : At o v (192*T)) (hw : At o w (-832))
    (hr : u*a+v*z+w*m = 0) : a = 0 ∧ z = 0 ∧ m = 0 := by
  obtain ⟨r,hlog,he⟩ := h.log hu (by norm_num)
  have hx := (h.num 2).mul h he
  have hv' := ((h.num 2).mul h (hv.euler h)).add h
    (((((h.num 4).neg h).sub h b.hd).sub h hx).mul h hv)
  have hw' := ((((h.num 2).mul h (hw.euler h)).add h (hu.mul h b.hf)).add h
    (hv.mul h b.hs)).add h (((((h.num 8).neg h).sub h b.hd).sub h hx).mul h hw)
  obtain ⟨hz,hm⟩ := p.two h b (by convert hv' using 1; ring)
    (by convert hw' using 1; linear_combination -2304*b.sq) (p.third hlog hr)
  rw [hz,hm,mul_zero,mul_zero,add_zero,add_zero] at hr
  exact ⟨hu.cancel h (by norm_num) hr,hz,hm⟩

theorem four (hy : At o y (128*T)) (hu : At o u 128) (hv : At o v (-16*T))
    (hw : At o w 144) (hr : y*l+u*a+v*z+w*m = 0) :
    l = 0 ∧ a = 0 ∧ z = 0 ∧ m = 0 := by
  have hn : 128*T ≠ 0 := by
    intro he
    have hT := (mul_eq_zero.mp he).resolve_left (by norm_num)
    have ht := b.sq
    rw [hT] at ht
    norm_num at ht
  obtain ⟨r,hlog,he⟩ := h.log hy hn
  have hx := (h.num 2).mul h he
  have hu' := ((h.num 2).mul h (hu.euler h)).add h ((b.hd.sub h hx).mul h hu)
  have hv' := (((h.num 2).mul h (hv.euler h)).add h hy).add h
    ((((h.num 4).neg h).sub h hx).mul h hv)
  have hw' := (((((h.num 2).mul h (hw.euler h)).add h (hy.mul h b.hn)).add h
    (hu.mul h b.hf)).add h (hv.mul h b.hs)).add h ((((h.num 8).neg h).sub h hx).mul h hw)
  obtain ⟨ha,hz,hm⟩ := p.three h b (by convert hu' using 1; norm_num)
    (by convert hv' using 1; ring) (by convert hw' using 1; linear_combination 64*b.sq) (p.second hlog hr)
  rw [ha,hz,hm,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at hr
  exact ⟨hy.cancel h hn hr,ha,hz,hm⟩

theorem five (hx : At o x 16) (hy : At o y (-64*T)) (hu : At o u 32)
    (hv : At o v 0) (hw : At o w (-68)) (hr : x*q+y*l+u*a+v*z+w*m = 0) :
    q = 0 ∧ l = 0 ∧ a = 0 ∧ z = 0 ∧ m = 0 := by
  obtain ⟨r,hlog,he⟩ := h.log hx (by norm_num)
  have ht := (h.num 2).mul h he
  have hy' := (((h.num 2).mul h (hy.euler h)).add h (hx.mul h b.hg)).sub h (ht.mul h hy)
  have hu' := (((h.num 2).mul h (hu.euler h)).add h (hx.mul h b.hi)).add h
    ((b.hd.sub h ht).mul h hu)
  have hv' := ((((h.num 2).mul h (hv.euler h)).add h (hx.mul h b.hj)).add h hy).add h
    ((((h.num 4).neg h).sub h ht).mul h hv)
  have hw' := ((((((h.num 2).mul h (hw.euler h)).add h (hx.mul h b.hk)).add h
    (hy.mul h b.hn)).add h (hu.mul h b.hf)).add h (hv.mul h b.hs)).add h
    ((((h.num 8).neg h).sub h ht).mul h hw)
  obtain ⟨hl,ha,hz,hm⟩ := p.four h b (by convert hy' using 1; ring)
    (by convert hu' using 1; norm_num) (by convert hv' using 1; ring)
    (by convert hw' using 1; linear_combination 64*b.sq) (p.first hlog hr)
  simp only [hl,ha,hz,hm,mul_zero,add_zero] at hr
  exact ⟨hx.cancel h (by norm_num) hr,hl,ha,hz,hm⟩

end Triangular
end QS.IndependentClock.Direction
