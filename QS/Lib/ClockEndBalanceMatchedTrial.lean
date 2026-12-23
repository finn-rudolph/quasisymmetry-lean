module

public import QS.Lib.ClockEndBalanceMatchedRate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Homogeneous trials vanish. At the possible first harmonic the
only remaining variation is a prescribed change of the spin and
the tilt correction. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial.Trial

open ActiveClock IntermediateField LaurentSeries

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t a b v j x : ℂ}
variable (h : Trial f t a b v j)
include h

theorem sample (hx : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x)) :
    Sample f 1 t a b x v (5*t/18) := by
  refine ⟨h.match₂.fast,h.match₂.real_B,h.tilt,h.rate,h.spin,f.lift hx,f.lift ?_,h.vcos,h.vsin⟩
  have hh : w.small (u.K⁻¹/f.e) := by
    right
    rw [w.law.div (inv_ne_zero u.nK) f.nz,w.law.inv u.nK,K,w.law.pow u.nk,Nat.cast_ofNat]
    linarith [h.early,f.pole]
  have ht := hh.mul (w.return_mode (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1))
  convert (Coupled.zero ht).sub ((AtValue.fixed w Complex.I).mul hx) using 1
  · ring
  · linear_combination u.n*x*Complex.I_sq

theorem vanish (hx : AtValue w (u.cosMode 1 1/u.K/f.e) 0) :
    a = 0 ∧ b = 0 ∧ v = 0 ∧ j = 0 := by
  have he := (h.sample (x := 0) (by rwa [mul_zero])).system
  rw [h.match₂.hr,h.match₂.ht] at he
  obtain ⟨ha,hb,hv⟩ := he.matched_homogeneous h.frequency h.interval.1 h.interval.2
  have hz := h.riccati
  rw [ha,hb,mul_zero,mul_zero,zero_div,add_zero,add_zero] at hz
  have hn : (w.index f.e:ℂ)+4/3 ≠ 0 := by
    have hn : ((w.index f.e+4/3:ℚ):ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (show w.index f.e+4/3 ≠ 0 by linarith [h.interval.1])
    push_cast at hn
    exact hn
  exact ⟨ha,hb,hv,(mul_eq_zero.mp hz).resolve_left hn⟩

theorem forced (hx : AtValue w (u.cosMode 1 1/u.K/f.e) (Complex.I*u.n*x))
    (hl : w.index f.e = -1/3) : a = 0 ∧ b = -3*x/2 ∧ v = 0 ∧ j = 3*x := by
  have he := (h.sample hx).system
  have hf := h.frequency
  rw [h.match₂.hr,h.match₂.ht,hl] at he
  rw [hl] at hf
  obtain ⟨ha,hb,hv⟩ := he.matched_column hf
  have hz := h.riccati
  rw [hl,ha,hb] at hz
  push_cast at hz
  exact ⟨ha,hb,hv,by linear_combination hz⟩

end QS.ClockCurve.Curve.Rates.Indicial.Trial
