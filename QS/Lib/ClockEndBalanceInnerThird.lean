module

public import QS.Lib.ClockEndBalanceInnerEven
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The variation of the matched third cosine is also determined
by its frequency. Its required sign is incompatible with N. -/

public section

namespace QS.ClockCurve.Curve.Rates.Band.Fit

open ActiveClock TaylorField LaurentSeries IntermediateField Coupled

variable {u : Curve} {w : EndPlace u} {f : Grid w} {a x j : ℂ} (h : Fit f a x j)
include h

theorem short31 : f.Has (u.cosMode 3 1/u.k^4) 0 0 := by
  have hi : TransportPairs.slot 3 1 := by unfold TransportPairs.slot; decide
  apply f.lift
  apply Coupled.zero
  by_cases hs : u.present 3 1
  · obtain ⟨hn,ho⟩ := (w.phase_exact (by decide) hi hs).1
    right
    rw [w.law.div (div_ne_zero hn (pow_ne_zero _ u.nk)) f.nz,w.law.div hn (pow_ne_zero _ u.nk),
      w.law.pow u.nk,ho,Nat.cast_one,Nat.cast_ofNat]
    linarith [h.early,h.fix.clock.1,f.pole]
  obtain ⟨hc,_⟩ := inactive_zero u.hr u.hs (by decide) hi hs
  exact Or.inl (by rw [cosMode,hc,zero_div,zero_div])

theorem short33 : f.Has ((u.cosMode 3 3-c Complex.I*u.sinMode 3 3)/u.k^4) 0 0 := by
  have hi : TransportPairs.slot 3 3 := by unfold TransportPairs.slot; decide
  apply f.lift
  apply Coupled.zero
  rw [u.minus (by decide) hi]
  have he := h.early_zero.mul (w.reg.mul_mem
    (w.reg.mul_mem (w.const (2*starRingEnd ℂ (u.amp 3 3))) (w.reg.pow_mem (w.inv_mem w.pole.le) 3))
    (w.reg.pow_mem (w.inv_mem f.pole.le) 3))
  convert he using 1
  ring

theorem direct_value : AtValue w (j₃ u) (3*Complex.I*u.n^3) := by
  have he := ((AtValue.fixed w (-72)).mul h.short31.val).add ((AtValue.fixed w 216).mul h.fix.hm)
  convert he using 1
  · unfold j₃; ring
  · ring

theorem peak (hc : Coupled.test = true) (hn : Band.testN = true) :
    f.Has (c (2*u.amp 3 3)*u.z^3/u.k^4) (Complex.I*u.n^3/36) (Complex.I*u.n^3*j/9) := by
  obtain ⟨b,hb⟩ := h.third hc hn
  obtain rfl := hb.val.unique h.direct_value
  have he := ((f.const (1/108)).mul (hb.sub ((f.const (-72)).mul h.short31))).sub h.short33
  rw [← u.plus (by decide) (by unfold TransportPairs.slot; decide)]
  convert he using 1
  · unfold j₃
    have hs : c (1/108) * c 216 = (2:Ser) := by
      rw [← map_mul,show (1/108:ℂ)*216 = 2 by norm_num,map_ofNat]
    linear_combination -(u.cosMode 3 3/u.k^4)*hs
  · ring
  · ring

theorem impossible (hc : Coupled.test = true) (hn : Band.testN = true) : False := by
  let y := c (2*u.amp 3 3)*u.z^3/u.k^4
  have hy : y ∈ u.E := div_mem (mul_mem (C_mem _ _) (pow_mem u.E_z 3)) (pow_mem u.state.1 _)
  have hd : derivative ℂ y = (c (Complex.I*(3*u.n))-c 4*u.P)*y := by
    unfold y
    rw [div_eq_mul_inv,derivative_mul,derivative_mul,derivative_C,u.Dzpow,derivative_inv
      (pow_ne_zero _ u.nk),derivative_pow,Nat.cast_ofNat,P,map_ofNat]
    have hk := u.nk
    field_simp
    ring
  have hz := h.peak hc hn
  have hv := hz.D hy h.rate
  rw [hd] at hv
  have ht := hv.unique (((f.const (Complex.I*(3*u.n))).sub ((f.const 4).mul h.rate)).mul hz)
  rw [Grid.speed,h.index,h.fix.hr,EndPlace.rate,EndPlace.rate,h.solved] at ht
  push_cast at ht
  apply mul_ne_zero (pow_ne_zero 2 Complex.I_ne_zero) (mul_ne_zero (pow_ne_zero 4 u.nn) h.nonzero)
  linear_combination -6*ht

end QS.ClockCurve.Curve.Rates.Band.Fit
