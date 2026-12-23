module

public import QS.Lib.ClockSpinFirst
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The slow Riccati equation for k times the tilt error. After
the constant coefficient vanishes, multiplying by k once more
shifts the homogeneous rate to zero, so no pole can remain. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock TaylorField LaurentSeries IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {t a b x y z : ℂ}

def alpha (t : ℂ) := -Complex.I*t*(3/2)
def beta (u : Curve) (x : ℂ) := -Complex.I*x/u.n
def p₀ (u : Curve) := Complex.I*u.n*(2/3-1)
def hom (u : Curve) := u.P+u.p-c (Complex.I*u.n)
def force (u : Curve) (t x : ℂ) :=
  hom u*c (beta u x) + (u.p-c (p₀ u))*u.k*c (alpha t) +
    (u.Y/u.k-c t)*u.k*c (2*u.n) - c (u.n^2)*u.k⁻¹*u.k⁻¹

theorem tilt_diff_D (u : Curve) (t x : ℂ) :
    derivative ℂ (u.k*tiltDiff u t) =
    hom u*(u.k*tiltDiff u t-c (beta u x)) + force u t x := by
  have he : (p₀ u-Complex.I*u.n)*alpha t+2*u.n*t = 0 := by
    rw [p₀,alpha]
    linear_combination 2*u.n*t*Complex.I_sq
  have hh := congrArg c he
  simp only [map_add,map_sub,map_mul,map_zero,map_ofNat] at hh
  rw [tiltDiff,derivative_mul,map_sub,derivative_C,u.tilt_D,← u.pn,
    show derivative ℂ u.k = u.P*u.k by rw [Curve.P,div_mul_cancel₀ _ u.nk],
    force,hom,map_mul c Complex.I,map_mul c 2,map_ofNat,map_pow]
  have hk := u.nk
  rw [show -Complex.I*t*(3/2) = alpha t from rfl]
  field_simp
  linear_combination u.k^3*hh

namespace SlowJet

variable (h : SlowJet w t a b x y z)
include h

theorem P_jet : Jet w u.P (speed₀ u) (Complex.I*t*(3/2-a)) := by
  have hp := (h.jet.p.sub h.jet.x).low h.hk
  rw [show u.p-u.x = u.P by rw [u.pn]; ring] at hp
  simp only [slow] at hp
  unfold speed₀
  convert hp using 1 <;> ring

theorem tilt_val : AtValue w (u.k*tiltDiff u t) (beta u x) := by
  have hx := h.jet.x
  change Two w u.x (-Complex.I*u.n) (alpha t) (beta u x) at hx
  unfold Two Jet at hx
  unfold AtValue
  convert hx using 1
  rw [tiltDiff,Curve.tilt,alpha,map_mul c (-Complex.I),map_neg,neg_mul (c Complex.I),sub_neg_eq_add]
  ring

theorem force_jet :
    ∃ v, Jet w (force u t x) (-2*x/3+3*a/2-2*b) v := by
  have hp : Two w u.p (p₀ u) (-Complex.I*t*a) (beta u y) := h.jet.p
  have hy : Two w (u.Y/u.k) t (t^2*b/u.n) (t*z/u.n^2) := h.jet.Y
  have h₀ := (h.P_jet.add (hp.low h.hk)).sub₁ (Jet.const w (Complex.I*u.n))
  have h₁ := h₀.mul h.hk (Jet.const w (beta u x))
  have h₂ := Jet.mul h.hk hp (Jet.const w (alpha t))
  have h₃ := Jet.mul h.hk hy (Jet.const w (2*u.n))
  have h₄ := ((Jet.const w (u.n^2)).step h.hk).step h.hk
  have hj := ((h₁.add h₂).add h₃).sub₁ h₄
  have hr : (speed₀ u+p₀ u-Complex.I*u.n)*beta u x+ -Complex.I*t*a*alpha t+
      t^2*b/u.n*(2*u.n)-0 = -2*x/3+3*a/2-2*b := by
    have hn := u.nn
    rw [speed₀,p₀,beta,alpha]
    field_simp
    ring_nf
    rw [Complex.I_sq,h.spin]
    ring
  rw [hr] at hj
  exact ⟨_,hj⟩

theorem tilt_next : x = slowX u ∧ u.k*(u.k*tiltDiff u t-c (beta u x)) ∈ w.reg := by
  have hh : AtValue w (hom u) (-speed₀ u) := by
    have hp : AtValue w u.p (p₀ u) := (h.jet.p.low h.hk).first h.hk
    unfold hom
    convert (h.speed.add hp).minus (AtValue.fixed w (Complex.I*u.n)) using 1
    rw [speed₀,p₀]
    ring
  have hm : u.k*tiltDiff u t ∈ u.E := mul_mem u.state.1 (sub_mem u.tilt_E (C_mem _ _))
  have hd := w.D_small hm h.tilt_val.regular
  rw [tilt_diff_D u t x] at hd
  have hf : w.small (force u t x) := by
    have he := (show w.small _ from h.tilt_val).mul hh.regular
    rw [mul_comm] at he
    simpa only [add_sub_cancel_left] using hd.sub he
  obtain ⟨v,hv⟩ := h.force_jet
  have he := hf.sub (hv.first h.hk)
  rw [sub_sub_cancel] at he
  have hx := he.const_zero
  constructor
  · rw [h.first.1,h.first.2.1] at hx
    unfold slowX
    linear_combination -3*hx/2
  rw [Jet,hx,map_zero,sub_zero] at hv
  have hb := w.reg.add_mem hv.regular (w.const v)
  rw [sub_add_cancel] at hb
  apply w.no_resonance (b := u.P+hom u) (s := 0) le_rfl
    (mul_mem u.state.1 (sub_mem hm (C_mem _ _)))
  · change AtValue w _ _
    convert h.speed.add hh using 1
    rw [EndPlace.rate,Rat.cast_zero,mul_zero,add_neg_cancel]
  convert hb using 1
  rw [derivative_mul,map_sub,derivative_C,tilt_diff_D u t x,
    show derivative ℂ u.k = u.P*u.k by rw [Curve.P,div_mul_cancel₀ _ u.nk]]
  ring

end SlowJet

end

end QS.ClockCurve.Curve.SpinJet
