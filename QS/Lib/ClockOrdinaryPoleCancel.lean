module

public import QS.Lib.ClockOrdinaryPoleEdge
public import QS.Lib.ClockCurveExclusionHarmonic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Cancellation of the negative powers of 1/k. The definition of
F already includes the factor 1/2. For the fast chart the constant
and first correction in x both enter the principal part of F. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

variable {u : Curve} {v : Place} {r a : ℂ}

theorem square_regular (h : OrdinaryPole u v) (f : Ser) (α β : ℂ)
    (hf : (f-c α*u.k-c β)*u.k ∈ v.reg) :
    f^2 - c α^2*u.K - 2*c α*c β*u.k ∈ v.reg := by
  have ht := v.reg.mul_mem hf (v.small_inv h.pole).regular
  rw [mul_inv_cancel_right₀ u.nk] at ht
  have hs := v.reg.add_mem ht (v.const β)
  rw [sub_add_cancel] at hs
  have hc : (2:Ser)*c α ∈ v.reg := by
    simpa only [map_ofNat] using v.reg.mul_mem (v.const 2) (v.const α)
  convert v.reg.add_mem (v.reg.pow_mem hs 2) (v.reg.mul_mem hc hf) using 1
  unfold K
  ring

structure FastTerms (u : Curve) (v : Place) (r a : ℂ) : Prop where
  sq : a^2 = -u.n^2/2
  speed : (u.P-c r*u.k)*u.k ∈ v.reg
  tilt : (u.k*u.x-c a*u.k-c (2*r*u.n^2))*u.k ∈ v.reg
  spin : u.Y ∈ v.reg

structure LinearTerms (u : Curve) (v : Place) (r : ℂ) : Prop where
  speed : (u.P-c r*u.k)*u.k ∈ v.reg
  tilt : (u.x-c r*u.k)*u.k ∈ v.reg
  spin : u.Y ∈ v.reg

theorem LinearTerms.cancel (g : LinearTerms u v r) (h : OrdinaryPole u v) (hr : r^2 = 5/583) :
    u.H (20/583) 0 ∈ v.reg := by
  have hp : (u.p-c (2*r)*u.k-c 0)*u.k ∈ v.reg := by
    convert v.reg.add_mem g.speed g.tilt using 1
    rw [u.pn,map_mul,map_ofNat,map_zero]
    ring
  have he := h.square_regular u.p (2*r) 0 hp
  have hh : c (2*r)^2 = c ((20/583:ℝ):ℂ) := by
    rw [← map_pow,mul_pow,hr]
    norm_num
  rw [hh,map_zero,mul_zero,zero_mul,sub_zero] at he
  rw [H,G,Complex.ofReal_zero,map_zero,zero_mul,sub_zero,add_sub_right_comm]
  exact v.reg.mul_mem (v.reg.pow_mem (v.const _) 2) (v.reg.add_mem he (v.reg.pow_mem g.spin 2))

theorem FastTerms.cancel (g : FastTerms u v r a) (h : OrdinaryPole u v) (hr : r^2 = -1/4) :
    u.H (-1/2) 1 ∈ v.reg := by
  have hi := (v.small_inv h.pole).regular
  have hx := v.reg.mul_mem g.tilt hi
  rw [mul_inv_cancel_right₀ u.nk] at hx
  have hp : (u.p-c r*u.k-c a)*u.k ∈ v.reg := by
    convert v.reg.add_mem g.speed (v.reg.add_mem hx (v.const (2*r*u.n^2))) using 1
    rw [u.pn]
    ring
  have he := h.square_regular u.p r a hp
  have ht := h.square_regular (u.k*u.x) a (2*r*u.n^2) g.tilt
  have hn : c u.n ≠ 0 := (map_ne_zero c).mpr u.nn
  have hc : (2:Ser)⁻¹ ∈ v.reg := by simpa only [map_ofNat] using v.inv_const 2
  have hk : u.K⁻¹ ∈ v.reg := by rw [K,← inv_pow]; exact v.reg.pow_mem hi _
  have hs := v.reg.pow_mem (v.const u.n) 2
  have hz := v.reg.sub_mem (v.reg.mul_mem hs (v.reg.add_mem he (v.reg.pow_mem g.spin 2)))
    (v.reg.mul_mem (v.reg.add_mem ht (v.reg.mul_mem hs hk)) hc)
  have hh : c r ^ 2 = -1/4 := by rw [← map_pow,hr,map_div₀,map_neg,map_one,map_ofNat]
  have ha : c a ^ 2 = -c u.n^2/2 := by rw [← map_pow,g.sq,map_div₀,map_neg,map_pow,map_ofNat]
  convert hz using 1
  simp only [H,G,F,hh,ha,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_ofNat,map_div₀,map_neg,map_one,map_ofNat,map_mul,map_pow]
  have hnk := u.nk
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  unfold K
  field_simp
  ring

end

end QS.ClockCurve.Curve.OrdinaryPole
