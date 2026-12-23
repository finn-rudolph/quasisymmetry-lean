module

public import QS.Lib.ClockSpinFull
public import QS.Lib.ClockCurveExclusionIdentify
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the full-speed expansion directly from the integral
principal parts, without appealing to any classification of poles. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField

variable {u : Curve} {w : EndPlace u} {r L t : ℂ}

private theorem signed_square {a b : Ser} (hn : b ∉ w.reg)
    (he : a^2-b^2 ∈ w.reg) : w.small (a+b) ∨ w.small (a-b) := by
  have h : (a-b)*(a+b) ∈ w.reg := by rwa [mul_comm,← sq_sub_sq]
  have cancel {x y : Ser} (hx : x ∉ w.reg) (hp : x*y ∈ w.reg) : w.small y := by
    have hx' : w.o x < 0 := lt_of_not_ge (fun h' => hx (Or.inr h'))
    have hh := (w.small_inv hx').mul hp
    rwa [inv_mul_cancel_left₀ (show x ≠ 0 from fun hz => hx (Or.inl hz))] at hh
  by_cases hc : a-b ∈ w.reg
  · right
    rw [mul_comm] at h
    apply cancel _ h
    intro hr
    have hb := w.reg.sub_mem hr hc
    apply hn
    have hn' := two_ne
    convert w.div_const hb 2 using 1
    rw [map_ofNat]
    field_simp
    ring
  exact Or.inl (cancel hc h)

theorem IntegralTop.root (h : IntegralTop w r L) (hc : FullAt w r L) :
    ∃ t, Expansion w r L t := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq u.g (by decide : 0 < 2)
  have ns : s ≠ 0 := fun hz => hc.ng (by rw [← hs,hz]; ring)
  have hn : c (s*r)*u.z+c (s*L) ∉ w.reg := by
    intro hr
    have h₁ := w.reg.sub_mem hr (w.const (s*L))
    rw [add_sub_cancel_right] at h₁
    have h₂ := (w.small_inv w.pole).mul h₁
    rw [mul_comm (c (s*r)),inv_mul_cancel_left₀ u.nz] at h₂
    exact mul_ne_zero ns hc.nr h₂.const_zero
  have he : (c u.n*u.k)^2-(c (s*r)*u.z+c (s*L))^2 ∈ w.reg := by
    convert w.reg.sub_mem h.1 (w.const (u.g*L^2)) using 1
    simp only [topK,scaledK,← hs,map_mul,map_ofNat,map_pow]
    ring
  have herr : ∃ t, t^2 = u.g ∧ w.small (c u.n*u.k+c (t*r)*u.z+c (t*L)) := by
    rcases signed_square hn he with h₁ | h₁
    · exact ⟨s,hs,by rwa [add_assoc]⟩
    · refine ⟨-s,by rwa [neg_sq],?_⟩
      convert h₁ using 1
      simp only [neg_mul,map_neg]
      ring
  obtain ⟨t,ht,ha⟩ := herr
  have hk : w.o u.k < 0 := by
    by_contra! hk
    have hb := w.reg.sub_mem (w.reg.sub_mem ha.regular (w.const (t*L)))
      (w.reg.mul_mem (w.const u.n) (show u.k ∈ w.reg from Or.inr hk))
    rw [add_sub_cancel_right,add_sub_cancel_left] at hb
    have hg := (w.small_inv w.pole).mul hb
    rw [mul_comm (c (t*r)),inv_mul_cancel_left₀ u.nz] at hg
    exact hc.ng (by rw [← ht,(mul_eq_zero.mp hg.const_zero).resolve_right hc.nr]; ring)
  refine ⟨t,hk,ht,ha,?_⟩
  have hp := w.reg.add_mem hc.partner.regular (w.const (2*u.g))
  rw [sub_add_cancel] at hp
  have hv := w.reg.sub_mem ha.regular (w.const (t*L))
  rw [add_sub_cancel_right] at hv
  apply w.cancel_reg u.cn (w.trivial _ u.nn)
  convert w.reg.add_mem (w.reg.mul_mem (w.const Complex.I) (w.reg.add_mem hc.f_top hp))
    (w.reg.mul_mem (w.const (2*Complex.I*t)) hv) using 1
  have hm := u.scaledA_eq
  have hsA : u.scaledA = c u.n*u.k^2*u.x := by
    rw [scaledA,A,K]
    have ho := u.cn
    field_simp
  rw [hsA,scaledK] at hm
  simp only [tilt,← ht,map_mul,map_ofNat,map_pow]
  linear_combination hm

namespace SpinJet

theorem full_input (ha : u.NoEarly) (he : Expansion w r L t) (hc : FullAt w r L)
    (hi : IntegralTop w r L) (ht : t ≠ 0) :
    ∃ a b d, Second w (full u L t a b d) := by
  have hx : ((u.x-c (-Complex.I*u.n))*u.k-c (-Complex.I*t*2))*u.k ∈ w.reg := by
    convert he.riccati using 1
    simp only [tilt,map_mul,map_neg,map_ofNat]
    ring
  have hp : ((u.p-c (Complex.I*u.n*(1-1)))*u.k-c (-Complex.I*t*(2-L)))*u.k ∈ w.reg := by
    convert w.reg.add_mem (he.p_bound ht hc.nr hi) he.riccati using 1
    simp only [u.pn,tilt,firstSpeed,sub_self,mul_zero,map_zero,map_sub,map_mul,map_neg,map_ofNat]
    ring
  have hy : ((u.Y/u.k-c t)*u.k-c (t^2*(2-L)/u.n))*u.k ∈ w.reg := by
    rw [sub_mul (u.Y/u.k),div_mul_cancel₀ _ u.nk,mul_comm]
    exact he.y_bound ht hi
  obtain ⟨a,ha'⟩ := Two.pick w u.state.2.2.2.1 hx
  obtain ⟨b,hb'⟩ := Two.pick w u.state.2.2.2.2.1 hp
  obtain ⟨d,hd'⟩ := Two.pick w (div_mem u.state.2.2.2.2.2 u.state.1) hy
  obtain ⟨hB,hC,_⟩ := hc.toCoeff.missing_second ha.2.1
  refine ⟨a*u.n/(-Complex.I),b*u.n/(-Complex.I),d*u.n^2/t,he.hk,ha,
    ⟨Complex.I_sq,hB,hC⟩,?_,?_,?_⟩
  · change Two w _ _ _ (-Complex.I*(a*u.n/(-Complex.I))/u.n)
    rwa [mul_div_cancel₀ _ (neg_ne_zero.mpr Complex.I_ne_zero),mul_div_cancel_right₀ _ u.nn]
  · change Two w _ _ _ (-Complex.I*(b*u.n/(-Complex.I))/u.n)
    rwa [mul_div_cancel₀ _ (neg_ne_zero.mpr Complex.I_ne_zero),mul_div_cancel_right₀ _ u.nn]
  · change Two w _ _ _ (t*(d*u.n^2/t)/u.n^2)
    rwa [mul_div_cancel₀ _ ht,mul_div_cancel_right₀ _ (pow_ne_zero 2 u.nn)]

end SpinJet

end QS.ClockCurve.Curve
