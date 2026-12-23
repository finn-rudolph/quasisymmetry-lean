module

public import QS.Lib.ClockCurveExclusionWeakRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Recover the affine cross identity for any speed directly from the leading and bounded terms at
a quadratic end. This avoids repeating the second coefficient comparison for the slow orbit. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

noncomputable section

def weightF (r v : ℂ) := (1+r)/2+r*(1-2*v)/4

def restE (u : Curve) (r v : ℂ) :=
  u.cross + c (u.n^2*(1+r))*u.K - c (u.n^2*weightF r v)*u.f

structure QuadraticEnd {u : Curve} (w : EndPlace u) (r a v b d : ℂ) : Prop where
  pole : w.o u.K < 0
  na : a ≠ 0
  quad : u.K = c a*(u.offset b)^2+c d
  rate : u.spinDiff r v ∈ w.reg

namespace QuadraticEnd

variable {u : Curve} {w : EndPlace u} {r a v b d : ℂ} (h : QuadraticEnd w r a v b d)

include h

theorem tiny : w.small (u.f/u.K) := by
  have hr : (u.offset b)^2/u.K ∈ w.reg := by
    have he : u.offset b^2/u.K = (1-c d/u.K)/c a := by
      have hn := (map_ne_zero c).mpr h.na
      have hk := u.nK
      field_simp
      linear_combination -h.quad
    rw [he]
    exact w.div_const (w.reg.sub_mem w.reg.one_mem (w.div_mem (w.const d) h.pole.le)) _
  have hs := (w.small_inv h.pole).mul hr
  have hx : w.small (u.offset b/u.K * (u.offset b/u.K)) := by
    convert hs using 1
    ring
  have ht := (hx.factor.elim id id).add ((w.small_inv h.pole).mul (w.const b))
  convert ht using 1
  rw [offset,f]
  ring

theorem unit : u.A/u.K ≠ 0 ∧ w.o (u.A/u.K) = 0 := by
  have hh : w.small ((u.A/u.K)^2-c (-1)) := by
    convert h.tiny.sub ((w.small_inv h.pole).mul (w.inv_mem h.pole.le)) using 1
    rw [map_neg,map_one,f]
    have hk := u.nK
    field_simp
    linear_combination -u.F_id
  obtain ⟨hn,ho⟩ := hh.unit (neg_ne_zero.mpr one_ne_zero)
  have ha : u.A/u.K ≠ 0 := fun he => hn (by rw [he]; ring)
  rw [w.law.pow ha,Nat.cast_ofNat] at ho
  exact ⟨ha,by linear_combination ho/2⟩

omit h in
theorem DK : derivative ℂ u.K/u.K ∈ w.reg := by
  rw [u.DK,mul_assoc,mul_div_assoc, mul_div_cancel_left₀ _ u.nK]
  exact w.reg.mul_mem (ofNat_mem w.reg 2) w.P_mem

theorem DF : derivative ℂ u.f/u.K ∈ w.reg := by
  have hk := u.nK
  have hh := w.D_ge (div_mem u.f_mem (show u.K ∈ u.E from pow_mem u.state.1 _))
    (w.mem.mp h.tiny.regular)
  have ht := w.reg.add_mem (w.mem.mpr hh) (w.reg.mul_mem h.tiny.regular (DK (w := w)))
  convert ht using 1
  rw [div_eq_mul_inv u.f u.K,derivative_mul,derivative_inv hk]
  field_simp
  ring

theorem deriv :
    derivative ℂ u.K = 2*c a*u.offset b*derivative ℂ u.f := by
  have he := congrArg (derivative ℂ) h.quad
  have ht : derivative ℂ (u.offset b) = derivative ℂ u.f := by
    change derivative ℂ (u.f-c b) = _
    rw [map_sub,derivative_C,sub_zero]
  rw [map_add,derivative_mul,derivative_C,derivative_C,derivative_pow,ht] at he
  push_cast at he
  linear_combination he

theorem df_product : u.f*derivative ℂ u.f/u.K ∈ w.reg := by
  have he := w.reg.add_mem (w.div_const (DK (w := w)) (2*a)) (w.reg.mul_mem (w.const b) h.DF)
  convert he using 1
  have ha := (map_ne_zero c).mpr h.na
  have hk := u.nK
  have h₂ := two_ne
  rw [h.deriv,offset,map_mul,map_ofNat,f]
  field_simp
  ring

end QuadraticEnd

end

end QS.ClockCurve.Curve
