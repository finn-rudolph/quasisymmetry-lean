module

public import QS.Lib.ClockCurveExclusionTerms
public import QS.Lib.ClockCurveExclusionFractionEnd
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the signed expansion directly from FullAt. The product
bounds the opposite phase, hence K is known through its linear term.
This extends the square-root step in ClockSpinIntegral to errors o(z),
before one knows whether a fractional term is present. -/

public section
namespace QS.ClockCurve.Curve.Branch

open TaylorField LaurentSeries ActiveClock

variable {u : Curve} {w : EndPlace u} {r L : ℂ}

private theorem split {a b : Ser} (h : w.small (a*b)) :
    w.small a ∨ w.small b := by
  by_cases ha : w.small a
  · exact Or.inl ha
  have hn : a ≠ 0 := fun hz => ha (Or.inl hz)
  have ho : w.o a ≤ 0 := le_of_not_gt fun he => ha (Or.inr he)
  right
  simpa only [mul_comm (a*b),inv_mul_cancel_left₀ hn] using h.mul (w.inv_mem ho)

theorem top (h : FullAt w r L) :
    TopTwo w.toPlace u.z u.scaledK (u.g*r^2) (2*u.g*L*r) := by
  have hp := w.reg.add_mem h.partner.regular (w.const (2*u.g))
  rw [sub_add_cancel] at hp
  have hv : u.scaledV + laurentConj u.scaledV = 2*(u.scaledK-u.scaledF) := by
    rw [scaledV,map_mul,map_pow,u.cn',u.cV,V,scaledK,scaledF,K]
    ring
  have hh := (w.small_inv w.pole).mul (w.reg.add_mem hp
    (w.reg.mul_mem (ofNat_mem w.reg 2) h.f_top))
  have hz := u.nz
  have hn := two_ne
  unfold TopTwo
  convert (((show w.small _ from h.v_top).add hh).mul (w.inv_const 2)) using 1
  simp only [map_ofNat,map_mul,map_pow,S,map_sub,map_one]
  field_simp
  linear_combination -hv

theorem signed (h : FullAt w r L) :
    ∃ t, t^2 = u.g ∧ w.small (c u.n*u.k+c (t*r)*u.z+c (t*L)) := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq u.g (by decide : 0 < 2)
  have hk := top h
  have hh := (hk.bound w.pole u.nz).2
  have hp : w.small ((c u.n*u.k/u.z+c (s*r))*(c u.n*u.k/u.z-c (s*r))) := by
    rw [← sq_sub_sq,div_pow,← map_pow,mul_pow s,hs]
    exact hh
  have he : ∃ t, t^2 = u.g ∧ w.small (c u.n*u.k/u.z+c (t*r)) := by
    rcases split hp with hd|hd
    · exact ⟨s,hs,hd⟩
    exact ⟨-s,by rwa [neg_sq],by rwa [neg_mul,map_neg,← sub_eq_add_neg]⟩
  obtain ⟨t,ht,ha⟩ := he
  have nt : t ≠ 0 := fun hz => h.ng (by rw [← ht,hz]; ring)
  let b := c u.n*u.k/u.z-c (t*r)
  have hb : w.small (b-c (-2*t*r)) := by
    convert ha using 1
    unfold b
    simp only [map_neg,map_ofNat,map_mul]
    ring
  obtain ⟨hn,ho⟩ := hb.unit (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) nt) h.nr)
  have hx : w.small ((c u.n*u.k+c (t*r)*u.z+c (t*L))*b) := by
    convert (show w.small _ from hk).add (ha.mul (w.const (t*L))) using 1
    simp only [b,scaledK,← ht,map_mul,map_pow,map_ofNat]
    have hz := u.nz
    field_simp
    ring
  exact ⟨t,ht,by simpa only [mul_assoc,mul_inv_cancel₀ hn,mul_one] using hx.mul (w.inv_mem ho.le)⟩

theorem expand (h : FullAt w r L) : ∃ t, Expansion w r L t := by
  obtain ⟨t,ht,ha⟩ := signed h
  have hv := w.reg.sub_mem ha.regular (w.const (t*L))
  rw [add_sub_cancel_right] at hv
  have hk : w.o u.k < 0 := by
    by_contra! hk
    have hb := w.reg.sub_mem hv
      (w.reg.mul_mem (w.const u.n) (show u.k ∈ w.reg from Or.inr hk))
    rw [add_sub_cancel_left] at hb
    have hg := (w.small_inv w.pole).mul hb
    rw [mul_comm (c (t*r)),inv_mul_cancel_left₀ u.nz] at hg
    exact h.ng (by rw [← ht,(mul_eq_zero.mp hg.const_zero).resolve_right h.nr]; ring)
  refine ⟨t,hk,ht,ha,?_⟩
  have hp := w.reg.add_mem h.partner.regular (w.const (2*u.g))
  rw [sub_add_cancel] at hp
  have hm := u.scaledA_eq
  have hsA : u.scaledA = c u.n*u.k^2*u.x := by
    rw [scaledA,A,K]
    have ho := u.cn
    field_simp
  rw [hsA,scaledK] at hm
  have hn := u.cn
  convert w.div_const (w.reg.add_mem (w.reg.mul_mem (w.const Complex.I) (w.reg.add_mem h.f_top hp))
    (w.reg.mul_mem (w.const (2*Complex.I*t)) hv)) u.n using 1
  simp only [tilt,← ht,map_mul,map_ofNat,map_pow]
  field_simp
  linear_combination hm

end QS.ClockCurve.Curve.Branch
