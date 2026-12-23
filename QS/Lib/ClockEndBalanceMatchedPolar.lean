module

public import QS.Lib.ClockEndBalanceMatchedTrial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! First variation of the three polarization differences in M.
Here the normalized speed and the scaled second harmonic have
zero variation, but the tilt correction does change. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial.Trial

open ActiveClock IntermediateField LaurentSeries TaylorField Coupled

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t x : ℂ}
variable (h : Trial f t 0 (-3*x/2) 0 (3*x))
include h

theorem first (hx : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x))
    (hl : w.index f.e = -1/3) :
    f.Has (leadM u * Coupled.first u) 0 (-7*u.n^2*x/6) := by
  have hh : w.small (u.k⁻¹/f.e) := by
    right
    have hr := h.match₂.hr
    rw [EndPlace.index,div_eq_iff w.pole.ne] at hr hl
    rw [w.law.div (inv_ne_zero u.nk) f.nz,w.law.inv u.nk]
    linarith [w.pole]
  have ht := hh.mul (w.return_mode (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1))
  have hv := (hx.mul h.match₂.correction).mul (AtValue.fixed w u.n⁻¹)
  have hm := h.match₂.fast.coupled.coeffM.mul ((Coupled.zero ht).sub hv)
  rw [h.match₂.hr] at hm
  apply f.lift
  convert hm using 1
  · rw [Coupled.first,tiltCorrection,map_mul,map_inv₀,K]
    have hk := u.nk
    have hn := u.cn
    have he := f.nz
    field_simp
    ring
  · push_cast
    have hn := u.nn
    field_simp
    linear_combination 756*t^2*x*Complex.I_sq-756*x*h.match₂.ht

theorem second : f.Has (Coupled.second u) (5*u.n/72) (-5*u.n*x/36) := by
  have hh := h.back.sub ((h.corr.mul h.vcos).mul (f.const u.n⁻¹))
  convert hh using 1
  · rw [Coupled.second,tiltCorrection,map_mul,map_inv₀,K]
    have hk := u.nk
    have hn := u.cn
    field_simp
    ring
  · have hn := u.nn
    field_simp
    linear_combination -1080*u.n*t^2*Complex.I_sq+1080*u.n*h.match₂.ht
  · have hn := u.nn
    field_simp
    linear_combination 1080*u.n*t^2*x*Complex.I_sq-1080*u.n*x*h.match₂.ht

theorem other : f.Has (Coupled.other u) (Complex.I*(5*u.n/72)) (Complex.I*(-5*u.n*x/36)) := by
  have hh := h.back.mul ((h.tilt.mul (f.const u.n⁻¹)).sub (f.const Complex.I))
  have hs := hh.add ((f.const Complex.I).mul h.second)
  simp only [zero_mul,zero_add,add_zero] at hs
  convert hs using 1
  rw [Coupled.other,Coupled.second,map_inv₀]
  have hk := u.nK
  have hn := u.cn
  field_simp
  linear_combination u.cosMode 2 2*c u.n*ci_sq

theorem polar : ∃ d, f.Has (polarM u) d (-40*u.n^2*x/9) := by
  have hp := h.rate.add h.tilt
  rw [← u.pn] at hp
  have hh := (f.const 24).mul (((f.const u.n).mul h.second).add (hp.mul h.other))
  rw [map_ofNat,h.match₂.hr,EndPlace.rate,EndPlace.rate] at hh
  push_cast at hh
  refine ⟨20*u.n^2/9,?_⟩
  convert hh using 1
  · rfl
  · linear_combination 5*u.n^2*Complex.I_sq/9
  linear_combination -10*u.n^2*x*Complex.I_sq/9

theorem lower (hx : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x))
    (hl : w.index f.e = -1/3) : ∃ d, f.Has (lowerM u) d (101*u.n^2*x/18) := by
  obtain ⟨d,hd⟩ := h.polar
  have he := exactM u
  rw [add_assoc] at he
  rw [eq_neg_of_add_eq_zero_left he]
  refine ⟨-(0+d),?_⟩
  convert ((h.first hx hl).add hd).neg using 1
  ring

end QS.ClockCurve.Curve.Rates.Indicial.Trial
