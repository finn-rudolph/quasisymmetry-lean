module

public import QS.Lib.ClockCurveExclusionRefine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The constant term of `spinDiff (-1) (center L)` at each end is purely imaginary. If the function
is a global real constant, it must therefore be zero. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock MomentField
open scoped ComplexConjugate

variable {u : Curve} {r L B d : ℂ} {p : EndPlace u}

theorem diff_scale (u : Curve) (L : ℂ) :
    c (u.n^2)*u.spinDiff (-1) (center L) =
    derivative ℂ u.scaledK + 2*c u.n*u.scaledA - 2*c (center L)*derivative ℂ u.scaledF := by
  rw [spinDiff,scaledK,mul_pow,scaledA,scaledF,f,two_mul u.F,map_add,← map_pow c,
    derivative_mul,derivative_C,derivative_mul,derivative_C,K,map_mul,map_neg,map_one,map_pow]
  ring

theorem diff_top (u : Curve) (r L : ℂ) :
    derivative ℂ (u.topK r L) + 2*c u.n*u.topA r L -
      2*c (center L)*derivative ℂ (u.topF r) = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  rw [u.D_topK,u.D_topF,center,map_sub,map_div₀,map_ofNat,map_one,map_mul,topA]
  ring

theorem RefineAt.J3 (h : RefineAt p r L B d) (hg : conj u.g = u.g) (hB : conj B = B) :
    ∃ e : ℂ, conj e = -e ∧ p.small (u.spinDiff (-1) (center L) - c e) := by
  let e := -2*Complex.I*(d-B-2*u.g)/u.n
  have he : conj e = -e := by
    unfold e
    rw [map_div₀,map_mul,map_mul,map_neg,map_ofNat,Complex.conj_I,map_sub,map_sub,
      map_mul,map_ofNat,h.cK,hB,hg,u.n_conj]
    ring
  refine ⟨e,he,?_⟩
  have heq : c (u.n^2)*c e = 2*c u.n*c (-Complex.I*(d-B-2*u.g)) := by
    have hn := u.cn
    unfold e
    simp only [map_pow,map_mul,map_neg,map_ofNat,map_div₀]
    field_simp
  have hk := p.D_small (sub_mem u.E_K (u.E_topK r L)) h.regularK
  have hf := p.D_small (sub_mem u.E_F (u.E_topF r)) h.f_top
  rw [map_sub] at hk hf
  have hd := (hk.add (h.smallA.mul (p.const (2*u.n)))).sub
    (hf.mul (p.const (2*center L)))
  have hn := pow_ne_zero 2 u.nn
  apply Higher.cancel p.law ((map_ne_zero c).mpr hn) (p.trivial _ hn)
  rw [mul_sub,u.diff_scale,heq]
  unfold Place.small at hd
  convert hd using 1
  rw [map_mul c 2 u.n,map_mul c 2 (center L),map_ofNat]
  linear_combination u.diff_top r L

theorem full_spin (hg : conj u.g = u.g) (hL : conj L = L) (hB : conj B = B)
    (hi : ∀ p : EndPlace u, ∃ r d, RefineAt p r L B d) :
    u.SpinTop (-1) u.mu (center L) (u.baseline B L) := by
  obtain ⟨_,_,hc⟩ := hi (Classical.choice u.infinity)
  refine ⟨by norm_num,div_ne_zero (pow_ne_zero 2 u.nn)
    (mul_ne_zero (by norm_num) hc.ng),by simp,?_,?_,?_,?_,?_⟩
  · rw [mu,map_div₀,map_mul,map_pow,map_ofNat,hg,u.n_conj]
  · rw [center,map_sub,map_div₀,map_one,map_ofNat,hL]
  · simp only [baseline,map_div₀,map_sub,map_mul,map_ofNat,map_pow,hB,hL,hg,u.n_conj]
  · intro p
    obtain ⟨_,_,h⟩ := hi p
    exact h.J2
  · intro p
    obtain ⟨_,_,h⟩ := hi p
    exact h.J3 hg hB

end QS.ClockCurve.Curve
