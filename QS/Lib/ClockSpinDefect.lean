module

public import QS.Lib.ClockSpinReality
public import QS.Lib.ClockCurveExclusionSpin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Remove the principal part and the common constant from f = 2F. The weighted remainder is
regular by the tilt estimate. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock TaylorField LaurentSeries
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {w : EndPlace u} {t a b x y z : ℂ}

def principal (u : Curve) (t : ℂ) := -3*t/u.n
def center (u : Curve) := (9/4-2*slowX u)/u.n^2
def remainder (u : Curve) (t : ℂ) := u.offset (center u)-c (principal u t)*u.k

theorem realCenter (u : Curve) : conj (center u) = center u := by
  simp only [center,map_div₀,map_pow,map_mul,map_sub,map_ofNat,realX,u.n_conj]

theorem principal_eq (u : Curve) (t : ℂ) :
    u.n^2*principal u t = -2*Complex.I*u.n*alpha t := by
  have hn := u.nn
  rw [principal,alpha]
  field_simp
  linear_combination -t*Complex.I_sq

theorem center_eq (u : Curve) (ht : t^2 = -1) :
    u.n^2*center u = alpha t ^2 - 2*Complex.I*u.n*beta u (slowX u) := by
  rw [center,mul_div_cancel₀ _ (pow_ne_zero 2 u.nn),alpha,beta]
  have hn := u.nn
  field_simp
  ring_nf
  rw [Complex.I_sq,ht]
  ring

theorem weighted_eq (u : Curve) (ht : t^2 = -1) :
    c (u.n^2) * (u.k*remainder u t) =
      u.k*tiltDiff u t*(u.tilt+c (alpha t)) -
      2*c Complex.I*c u.n*(u.k*(u.k*tiltDiff u t-c (beta u (slowX u)))) +
      c (u.n^2)*u.k⁻¹ := by
  have ha := congrArg c (principal_eq u t)
  have hb := congrArg c (center_eq u ht)
  simp only [map_mul,map_neg,map_pow,map_sub,map_ofNat] at ha hb
  have hf := u.scaledF_eq
  unfold scaledF at hf
  have hk : u.k*u.K⁻¹ = u.k⁻¹ := by rw [K,← inv_pow,pow_two,← mul_assoc,
    mul_inv_cancel₀ u.nk,one_mul]
  rw [remainder,offset,tiltDiff,show -Complex.I*t*(3/2) = alpha t from rfl,map_pow]
  linear_combination u.k*hf - u.k^2*ha - u.k*hb + c u.n^2*hk

namespace SlowJet

variable (h : SlowJet w t a b x y z)
include h

theorem weighted : u.k*remainder u t ∈ w.reg := by
  have hm := h.tilt_next.2
  rw [h.tilt_next.1] at hm
  have h₁ := w.reg.mul_mem h.second_tilt (w.reg.add_mem h.tilt_reg (w.const (alpha t)))
  have h₂ := w.reg.mul_mem (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 2)
    (w.const Complex.I)) (w.const u.n)) hm
  have h₃ := w.reg.mul_mem (w.const (u.n^2)) (w.inv_mem h.hk.le)
  have hr := w.reg.add_mem (w.reg.sub_mem h₁ h₂) h₃
  have hn := (map_ne_zero c).mpr (pow_ne_zero 2 u.nn)
  rw [← inv_mul_cancel_left₀ hn (u.k*remainder u t),weighted_eq u h.spin]
  exact w.reg.mul_mem (w.inv_const (u.n^2)) hr

theorem rem_reg : remainder u t ∈ w.reg := by
  simpa only [inv_mul_cancel_left₀ u.nk] using w.reg.mul_mem (w.inv_mem h.hk.le) h.weighted

theorem J2 : u.spinDef (-u.n^2/9) (center u) ∈ w.reg := by
  have ha : -u.n^2/9*(principal u t)^2 = 1 := by
    rw [principal,div_pow,mul_pow,h.spin]
    have hn := u.nn
    field_simp
    ring
  have hh := congrArg c ha
  rw [map_mul,map_pow,map_one] at hh
  have hv := w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 2) (w.const (principal u t))) h.weighted
  have hr := w.reg.add_mem (w.reg.pow_mem h.rem_reg 2) hv
  convert w.reg.neg_mem (w.reg.mul_mem (w.const (-u.n^2/9)) hr) using 1
  rw [spinDef,K,remainder]
  linear_combination -u.k^2*hh

end SlowJet

end

end QS.ClockCurve.Curve.SpinJet
