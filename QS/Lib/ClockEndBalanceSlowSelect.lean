module

public import QS.Lib.ClockEndBalanceGridPick
public import QS.Lib.ClockEndBalanceStationaryEnd
public import QS.Lib.ClockEndBalanceGridDeriv
public import QS.Lib.ClockEndBalanceSlowEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The first possible nonintegral axial order or oscillator
order. The logarithmic Riccati resonance is outside this range. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.SlowCase

open ActiveClock IntermediateField LaurentSeries

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t a b d : ℂ}

structure Axial (f : Grid w) (t a b : ℂ) : Prop where
  tilt : f.Has u.x (-Complex.I*u.n) 0
  rate : f.Has u.P (EndPlace.rate u (w.index u.k)) (Complex.I*u.n*a)
  spin : f.Has (u.Y/u.k) t (t*b)

namespace Limit

variable (h : Limit w t)
include h

theorem nonzero : t ≠ 0 := by intro e; have hh := h.value; rw [e] at hh; norm_num at hh

theorem clock : 3*w.o u.k = 2*w.o u.z := by
  have he := h.index
  rw [EndPlace.index,div_eq_iff w.pole.ne] at he
  linarith

theorem min_index (f : Grid w) : -2 < w.index f.e := by
  rw [EndPlace.index,lt_div_iff_of_neg w.pole]
  linarith [h.clock,f.last]

theorem tilt_zero (hx : f.Has u.x (-Complex.I*u.n) d)
    (hp : f.Has u.P (EndPlace.rate u (w.index u.k)) a)
    (ht : f.Has (u.Y/u.k) t b) : d = 0 := by
  have hk := (f.const 1).step.step.step.step
  have h₁ := ((f.const 1).sub hk)
  have h₂ := ((hx.mul hx).add (((f.const u.n).mul (f.const u.n)).mul h₁)).add
    (((f.const 2).mul (f.const u.n)).mul ht.step)
  have hd := hx.D u.state.2.2.2.1 hp
  rw [u.Dx] at hd
  rw [show u.x ^ 2 + c u.n ^ 2 * (1 - u.K⁻¹ ^ 2) + 2*c u.n*u.Y/u.K =
      u.x*u.x + (c u.n*c u.n)*(c 1-c 1*u.k⁻¹*u.k⁻¹*u.k⁻¹*u.k⁻¹) +
      c 2*c u.n*(u.Y/u.k*u.k⁻¹) by
        rw [K,map_one,map_ofNat,← inv_pow,div_eq_mul_inv,div_eq_mul_inv]; ring] at hd
  have hh := hd.unique h₂
  simp only [Grid.speed,EndPlace.rate,zero_mul,mul_zero,add_zero,sub_zero] at hh
  have hn : (w.index f.e:ℂ)+2 ≠ 0 := by
    exact_mod_cast (show w.index f.e + 2 ≠ 0 by linarith [h.min_index f])
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero u.nn) hn)
  linear_combination hh

theorem select {e : Ser} (he : Grid.Good w e) (hn : e ≠ 0) (hl : w.o e < -3*w.o u.k) :
    ∃ (f : Grid w) (a b r : ℂ), w.o f.e ≤ w.o e ∧ Axial f t a b ∧ AtValue w (e/f.e) r ∧
      ¬(a = 0 ∧ b = 0 ∧ r = 0) := by
  have hp : AtValue w u.P (EndPlace.rate u (w.index u.k)) := w.speed_near
  obtain ⟨x,hx,i,j,ex⟩ := Grid.prepare h.signed.hk u.state.2.2.2.1 h.signed.growing
  obtain ⟨y,hy,k,l,ey⟩ := Grid.prepare h.signed.hk (div_mem (u.E_closed _ u.state.1) u.state.1) hp
  obtain ⟨z,hz,m,n,ez⟩ := Grid.prepare h.signed.hk (div_mem u.state.2.2.2.2.2 u.state.1) h.spin
  obtain ⟨f,d,a,b,r,hf,hd,ha,hb,hr,hv⟩ := Grid.select h.signed.hk hx hy hz he hn hl
  have hx' : f.Has u.x (-Complex.I*u.n) d :=
    ⟨i,j,_,hd,by rw [mul_div_cancel₀ _ f.nz,ex]⟩
  have hp' : f.Has u.P (EndPlace.rate u (w.index u.k)) a :=
    ⟨k,l,_,ha,by rw [mul_div_cancel₀ _ f.nz]; exact ey⟩
  have ht' : f.Has (u.Y/u.k) t b :=
    ⟨m,n,_,hb,by rw [mul_div_cancel₀ _ f.nz,ez]⟩
  obtain rfl := h.tilt_zero hx' hp' ht'
  have h₁ := mul_ne_zero Complex.I_ne_zero u.nn
  refine ⟨f,a/(Complex.I*u.n),b/t,r,hf,⟨hx',?_,?_⟩,hr,?_⟩
  · rwa [mul_div_cancel₀ _ h₁]
  · rwa [mul_div_cancel₀ _ h.nonzero]
  rintro ⟨hₐ,hᵦ,hr⟩
  exact hv ⟨rfl,(div_eq_zero_iff.mp hₐ).resolve_right h₁,
    (div_eq_zero_iff.mp hᵦ).resolve_right h.nonzero,hr⟩

end Limit

end

end QS.ClockCurve.Curve.Rates.SlowCase
