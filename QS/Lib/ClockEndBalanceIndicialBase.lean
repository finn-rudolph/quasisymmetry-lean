module

public import QS.Lib.ClockEndBalanceEdge
public import QS.Lib.ClockEndBalanceGridPick
public import QS.Lib.ClockEndBalanceSlowLinearInput
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The three exceptional cases without a matched leading second
mode. Remove all integer terms of degree one and two when choosing
a first off-grid term of an axial variable. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Indicial

open ActiveClock IntermediateField LaurentSeries

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Grid w} {s : ℚ} {t a b x v : ℂ}

def Cases (r s : ℚ) (g : ℂ) :=
  (r = 1 ∧ s = -1 ∧ g = 13/2) ∨ (r = 7/16 ∧ s = 1 ∧ g = 1/32) ∨
    (r = 3/4 ∧ s = 1 ∧ g = -11/8)

structure Branch (w : EndPlace u) (s : ℚ) (t : ℂ) : Prop where
  fast : Fast w s t 0 0
  cases : Cases (w.index u.k) s (t^2)

structure Axis (f : Grid w) (s : ℚ) (t a b : ℂ) : Prop where
  branch : Branch w s t
  tilt : f.Has u.x (EndPlace.rate u (-s)) 0
  rate : f.Has u.P (EndPlace.rate u (w.index u.k)) (Complex.I*u.n*a)
  spin : f.Has (u.Y/u.k) t (t*b)

structure Fit (f : Grid w) (s : ℚ) (t a b x v : ℂ) : Prop extends Axis f s t a b where
  hcos : f.Has (u.cosMode 1 1/u.K) 0 (Complex.I*u.n*x)
  hsin : f.Has (u.sinMode 1 1/u.K) 0 (u.n*x)
  vcos : f.Has (u.cosMode 2 2/(u.K*u.k)) 0 (Complex.I*u.n^2*(t*v))
  vsin : f.Has (u.sinMode 2 2/(u.K*u.k)) 0 (u.n^2*(t*v))

namespace Branch

variable (h : Branch w s t)
include h

theorem point : (rapid w s t 0 0).Fits w := h.fast.coupled.fit

theorem real_B : u.B = 0 := by
  let z := rapid w s t 0 0
  have hv : z.profile u₁ := (Point.fast_rows h.point rfl).1
  have h₀ : z.env 27-z.env 25 = u.Δ := rfl
  have h₁ : z.env 26 = u.B := rfl
  simp only [Point.profile,u₁,u₀,Form.sum,Form.sq,Form.prod,Form.val,Slice.Lift.neg,
    z.j_val,z.s_val,z.r_val,z.a_val,z.t_val,h₁] at hv
  rw [show z.r = w.index u.k from rfl,show z.s = s from rfl,show z.a = 0 from rfl,
    show z.t = t from rfl] at hv
  push_cast at hv
  have he : u.Δ + Complex.I*s*u.B =
      1/2-(w.index u.k:ℂ)*s-(4*(w.index u.k:ℂ)*s-1)*t^2 := by
    rw [← h₀]
    linear_combination -hv/6
  have hg : starRingEnd ℂ (t^2) = t^2 := by
    rcases h.cases with ⟨_,_,h₁⟩|⟨_,_,h₁⟩|⟨_,_,h₁⟩ <;> rw [h₁] <;> simp [map_ofNat]
  have hc := congrArg (starRingEnd ℂ) he
  have hd : u.Δ-Complex.I*s*u.B =
      1/2-(w.index u.k:ℂ)*s-(4*(w.index u.k:ℂ)*s-1)*t^2 := by
    simpa [Δ,B,sub_eq_add_neg,map_ofNat,hg] using hc
  have hn : (s:ℂ) ≠ 0 := by rcases h.fast.sign.sign with hh|hh <;> simp [hh]
  exact (mul_eq_zero.mp (show Complex.I*s*u.B = 0 by linear_combination (he-hd)/2)).resolve_left
    (mul_ne_zero Complex.I_ne_zero hn)

theorem tilt_zero {d p q : ℂ} (hl : -2 < w.index f.e)
    (hx : f.Has u.x (EndPlace.rate u (-s)) d)
    (hp : f.Has u.P (EndPlace.rate u (w.index u.k)) p)
    (ht : f.Has (u.Y/u.k) t q) : d = 0 := by
  have hk := (f.const 1).step.step.step.step
  have h₁ := (f.const 1).sub hk
  have h₂ := ((hx.mul hx).add (((f.const u.n).mul (f.const u.n)).mul h₁)).add
    (((f.const 2).mul (f.const u.n)).mul ht.step)
  have hd := hx.D u.state.2.2.2.1 hp
  rw [u.Dx] at hd
  rw [show u.x ^ 2 + c u.n ^ 2 * (1 - u.K⁻¹ ^ 2) + 2*c u.n*u.Y/u.K =
      u.x*u.x + (c u.n*c u.n)*(c 1-c 1*u.k⁻¹*u.k⁻¹*u.k⁻¹*u.k⁻¹) +
      c 2*c u.n*(u.Y/u.k*u.k⁻¹) by
        rw [K,map_one,map_ofNat,← inv_pow,div_eq_mul_inv,div_eq_mul_inv]; ring] at hd
  have hh := hd.unique h₂
  simp only [Grid.speed,EndPlace.rate,Rat.cast_neg,zero_mul,mul_zero,add_zero,sub_zero] at hh
  have hi : w.index f.e < 0 := div_neg_of_pos_of_neg f.pos w.pole
  have hn : (w.index f.e:ℂ)+2*s ≠ 0 := by
    exact_mod_cast (show w.index f.e + 2*s ≠ 0 by
      rcases h.fast.sign.sign with he|he <;> linarith)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero u.nn) hn)
  linear_combination hh

theorem bound : w.index u.k ≤ 1 := by
  rcases h.cases with ⟨hr,_⟩|⟨hr,_⟩|⟨hr,_⟩ <;> linarith

theorem choose {e : Ser} (he : Grid.Good w e) (hn : e ≠ 0)
    (hl : 2*w.o e ≤ -3*w.o u.k) :
    ∃ (f : Grid w) (a b r : ℂ), w.o f.e ≤ w.o e ∧ Axis f s t a b ∧ AtValue w (e/f.e) r ∧
      ¬(a = 0 ∧ b = 0 ∧ r = 0) := by
  have hp : AtValue w u.P (EndPlace.rate u (w.index u.k)) := w.speed_near
  have hk := h.fast.sign.hk
  obtain ⟨x,hx,i,j,ex⟩ := Grid.prepare hk u.state.2.2.2.1 h.fast.sign.hx
  obtain ⟨y,hy,k,l,ey⟩ := Grid.prepare hk (div_mem (u.E_closed _ u.state.1) u.state.1) hp
  obtain ⟨z,hz,m,n,ez⟩ := Grid.prepare hk (div_mem u.state.2.2.2.2.2 u.state.1) h.fast.spin
  obtain ⟨f,d,a,b,r,hf,hd,ha,hb,hr,hv⟩ := Grid.select hk hx hy hz he hn (by linarith)
  have hx' : f.Has u.x (EndPlace.rate u (-s)) d :=
    ⟨i,j,_,hd,by rw [mul_div_cancel₀ _ f.nz,ex]⟩
  have hp' : f.Has u.P (EndPlace.rate u (w.index u.k)) a :=
    ⟨k,l,_,ha,by rw [mul_div_cancel₀ _ f.nz]; exact ey⟩
  have ht' : f.Has (u.Y/u.k) t b :=
    ⟨m,n,_,hb,by rw [mul_div_cancel₀ _ f.nz,ez]⟩
  have hi : -2 < w.index f.e := by
    have hh := h.bound
    rw [EndPlace.index,div_le_iff_of_neg w.pole] at hh
    rw [EndPlace.index,lt_div_iff_of_neg w.pole]
    linarith
  obtain rfl := h.tilt_zero hi hx' hp' ht'
  have h₁ := mul_ne_zero Complex.I_ne_zero u.nn
  refine ⟨f,a/(Complex.I*u.n),b/t,r,hf,⟨h,hx',?_,?_⟩,hr,?_⟩
  · rwa [mul_div_cancel₀ _ h₁]
  · rwa [mul_div_cancel₀ _ h.fast.nt]
  rintro ⟨hₐ,hᵦ,hr⟩
  exact hv ⟨rfl,(div_eq_zero_iff.mp hₐ).resolve_right h₁,
    (div_eq_zero_iff.mp hᵦ).resolve_right h.fast.nt,hr⟩

end Branch

end

end QS.ClockCurve.Curve.Rates.Indicial
