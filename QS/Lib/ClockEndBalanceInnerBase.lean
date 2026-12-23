module

public import QS.Lib.ClockEndBalanceInnerRates
public import QS.Lib.ClockEndBalanceGridPick
public import QS.Lib.ClockEndBalanceGridDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! At the last possible intermediate rate, the natural reference
for the variation is (Y/k)². Its order matches that of cos11/K.
Allow P to have an earlier variation until the Q equation is used. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Band

open ActiveClock IntermediateField LaurentSeries

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Grid w} {a x j : ℂ}

structure Fixed (w : EndPlace u) : Prop where
  base : Inner w 0 (1/4)
  hr : w.index u.k = 3/4
  hy : w.index u.Y = 1/2
  hm : AtValue w (u.cosMode 3 3/u.k^4) (Complex.I*(u.n^3*(1/72)))

def e (u : Curve) := u.Y/u.k

structure Fit (f : Grid w) (a x j : ℂ) : Prop where
  fix : Fixed w
  early : w.o f.e < -w.o u.k
  rate : f.Has u.P (EndPlace.rate u (w.index u.k)) (Complex.I*u.n*a)
  hcos : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x)
  gain : AtValue w (e u^2/f.e) j
  min : -1/2 ≤ w.index f.e
  change : j = 0 → x = 0 ∧ a ≠ 0

namespace Fixed

variable (h : Fixed w)
include h

theorem clock : 4*w.o u.k = 3*w.o u.z ∧ 2*w.o u.Y = w.o u.z := by
  have hr := h.hr
  have hy := h.hy
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hr hy
  constructor <;> linarith

theorem ne : e u ≠ 0 := div_ne_zero h.base.ny u.nk

theorem order : w.o (e u^2) = w.o u.z-2*w.o u.k := by
  rw [w.law.pow h.ne,Nat.cast_ofNat,e,w.law.div h.base.ny u.nk]
  linarith [h.clock.2]

theorem real_delta : u.B = 0 ∧ u.Δ = -1/4 := by
  let z := interior w 1 0 (1/4)
  have hz : z.Fits w := inner_point h.base.sign h.base.ny h.base.pair
  have hp := z.u₀_read.mp (Point.inner_rows hz ⟨rfl,h.base.ny,h.base.pole,h.base.lt⟩).1
  dsimp only [z,interior] at hp
  rw [h.hr] at hp
  push_cast at hp
  have he : u.Δ + Complex.I*u.B = -1/4 := by linear_combination hp/6
  have hc := congrArg (starRingEnd ℂ) he
  have hd : u.Δ-Complex.I*u.B = -1/4 := by simpa [Δ,B,sub_eq_add_neg,map_ofNat] using hc
  refine ⟨?_,by linear_combination (he+hd)/2⟩
  exact (mul_eq_zero.mp (show Complex.I*u.B = 0 by linear_combination (he-hd)/2)).resolve_left
    Complex.I_ne_zero

theorem reference : ∃ y, AtValue w (u.cosMode 1 1/u.K/e u^2) y := by
  have hi : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  apply w.regular_value (div_mem (div_mem (u.modes (by decide) hi).1 (pow_mem u.state.1 2))
    (pow_mem (div_mem u.state.2.2.2.2.2 u.state.1) _))
  by_cases hv : u.present 1 1
  · obtain ⟨hn,ho⟩ := (w.phase_exact (by decide) hi hv).1
    right
    change 0 ≤ w.o (u.cosMode 1 1/u.K/e u^2)
    rw [w.law.div (div_ne_zero hn u.nK) (pow_ne_zero _ h.ne),h.order,w.law.div hn u.nK,
      ho,K,w.law.pow u.nk,Nat.cast_one,Nat.cast_ofNat,one_mul,sub_self]
  obtain ⟨hz,_⟩ := inactive_zero u.hr u.hs (by decide) hi hv
  left
  rw [cosMode,hz,zero_div,zero_div]

theorem select : ∃ f : Grid w, ∃ a x j, Fit f a x j := by
  have hp : AtValue w u.P (EndPlace.rate u (w.index u.k)) := w.speed_near
  have hk := h.base.sign.hk
  have ho := h.order
  have hc := h.clock.1
  have hn := pow_ne_zero 2 h.ne
  have he : Grid.Good w (e u^2) :=
    ⟨pow_mem (div_mem u.state.2.2.2.2.2 u.state.1) _,fun _ => ⟨by linarith,by linarith,by linarith⟩⟩
  obtain ⟨y,hy,k,l,ey⟩ := Grid.prepare hk (div_mem (u.E_closed _ u.state.1) u.state.1) hp
  obtain ⟨f,b,b',b'',j,hf,hb,hb',hb'',hj,hv⟩ := Grid.select hk hy hy hy he hn (by linarith)
  obtain rfl := hb.unique hb'
  obtain rfl := hb.unique hb''
  obtain ⟨z,hz⟩ := h.reference
  have h₁ := mul_ne_zero Complex.I_ne_zero u.nn
  refine ⟨f,b/(Complex.I*u.n),z*j/(Complex.I*u.n),j,h,by linarith,?_,?_,hj,?_,?_⟩
  · rw [mul_div_cancel₀ _ h₁]
    exact ⟨k,l,_,hb,by rw [mul_div_cancel₀ _ f.nz]; exact ey⟩
  · rw [mul_div_cancel₀ _ h₁]
    convert hz.mul hj using 1
    have hh := f.nz
    have he₀ := h.ne
    field_simp
  · rw [EndPlace.index,le_div_iff_of_neg w.pole]
    linarith
  intro he'
  refine ⟨by rw [he',mul_zero,zero_div],fun h₀ => ?_⟩
  obtain rfl := (div_eq_zero_iff.mp h₀).resolve_right h₁
  exact hv ⟨rfl,rfl,rfl,he'⟩

end Fixed

namespace Fit

variable (h : Fit f a x j)
include h

theorem early_zero : w.small (u.k⁻¹/f.e) := by
  right
  rw [w.law.div (inv_ne_zero u.nk) f.nz,w.law.inv u.nk]
  exact sub_pos.mpr h.early

theorem tilt : f.Has u.x (-Complex.I*u.n) 0 := by
  obtain ⟨z,hz,_⟩ := h.fix.base.coupled.tilt_residue rfl (by rw [h.fix.hr]; norm_num)
  apply f.ratio
  rw [AtValue,map_zero,sub_zero]
  convert h.early_zero.mul hz.regular using 1
  rw [tiltCorrection,neg_mul,map_neg,K]
  have hk := u.nk
  field_simp
  ring

theorem short {m : ℕ} (hm : m ≤ 4) (hs : TransportPairs.slot m m) :
    w.small (u.K⁻¹*(u.sinMode m m+c Complex.I*u.cosMode m m)/f.e) := by
  rw [K,← inv_pow,pow_two,mul_div_right_comm,mul_div_right_comm]
  exact (h.early_zero.mul (w.inv_mem f.pole.le)).mul (w.return_mode hm hs)

theorem sine : AtValue w (u.sinMode 1 1/u.K/f.e) (u.n*x) := by
  have hm := h.short (by decide : 1 ≤ 4) (by unfold TransportPairs.slot; decide)
  convert (Coupled.zero hm).sub ((AtValue.fixed w Complex.I).mul h.hcos) using 1
  · ring
  · linear_combination u.n*x*Complex.I_sq

end Fit

end

end QS.ClockCurve.Curve.Rates.Band
