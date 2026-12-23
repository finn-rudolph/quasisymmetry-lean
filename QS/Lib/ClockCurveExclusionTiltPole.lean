module

public import QS.Lib.ClockCurveExclusionEuler
public import QS.Lib.ClockCurveExclusionRefine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! At a growing curvature pole, Riccati gives the signed limit
when Y/K tends to zero. A nonresonant scalar equation supplies all
the estimates of F and G needed in the bounded case. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField

variable {u : Curve} (w : EndPlace u)

theorem inv_K (hk : w.o u.k < 0) : w.small u.K⁻¹ := by
  apply w.small_inv
  rw [K,w.law.pow u.nk]
  exact mul_neg_of_pos_of_neg (by norm_num) hk

theorem Y_mem (hk : w.o u.k < 0) (ht : u.T ∈ w.reg) : u.Y ∈ w.reg := by
  rw [u.Yn,div_eq_mul_inv]
  exact w.reg.add_mem ht (w.reg.mul_mem (w.const _) (w.inv_K hk).regular)

theorem signed (hk : w.o u.k < 0) (hy : w.small (u.Y/u.K)) :
    w.small (u.x - c (-Complex.I*u.n)) ∨ w.small (u.x - c (Complex.I*u.n)) := by
  have ht := (hy.mul (w.const (2*u.n))).sub
    (((w.inv_K hk).mul (w.inv_K hk).regular).mul (w.const (u.n^2)))
  have he : w.small (derivative ℂ u.x - u.x^2 - c u.n^2) := by
    convert ht using 1
    rw [u.Dx,map_mul,map_ofNat,map_pow]
    ring
  have hx : u.x ∈ w.reg := by
    by_cases hn : u.x = 0
    · exact Or.inl hn
    by_contra hr
    have hh := w.log_near u.state.2.2.2.1 hn
    have hr' := w.reg.add_mem hh.regular (w.const (rate u (w.index u.x)))
    rw [sub_add_cancel] at hr'
    have hi : w.o u.x < 0 := lt_of_not_ge fun hh' => hr (Or.inr hh')
    apply hr
    convert w.reg.sub_mem hr' (w.div_mem
      (w.reg.add_mem he.regular (w.reg.pow_mem (w.const u.n) 2)) hi.le) using 1
    field_simp
    ring
  apply Place.small.factor
  convert (w.D_small u.state.2.2.2.1 hx).sub he using 1
  rw [map_mul,map_neg,map_mul]
  linear_combination -(c u.n^2)*ci_sq

theorem bounded_tilt (hk : w.o u.k < 0) (ht : u.T ∈ w.reg) (hr : w.index u.k ≤ 1)
    (hx : w.small (u.x-c (-Complex.I*u.n))) :
    u.K*(u.x+c Complex.I*c u.n) ∈ w.reg := by
  have h₁ : u.x+c Complex.I*c u.n ∈ u.E :=
    add_mem u.state.2.2.2.1 (mul_mem (C_mem _ _) (C_mem _ _))
  apply w.no_resonance (a := u.K*(u.x+c Complex.I*c u.n))
    (b := 2*u.P+u.x-c Complex.I*c u.n) (s := 2*w.index u.k-2)
    (by linarith) (mul_mem (pow_mem u.state.1 _) h₁)
  · convert (w.speed_near.mul (ofNat_mem w.reg 2)).add hx using 1
    let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
    simp only [rate,map_mul,map_neg,map_ratCast]
    push_cast
    ring
  have hr' := w.reg.sub_mem (w.reg.mul_mem (w.const (2*u.n)) (w.Y_mem hk ht))
    (w.reg.mul_mem (w.const (u.n^2)) (w.inv_K hk).regular)
  convert hr' using 1
  rw [derivative_mul,u.DK,map_add,← map_mul c Complex.I u.n,derivative_C,
    map_mul,map_mul,map_ofNat,map_pow,u.Dx]
  have hK := u.nK
  field_simp
  linear_combination u.K^2*c u.n^2*ci_sq

theorem bounded_at (hk : w.o u.k < 0) (ht : u.T ∈ w.reg) (hr : w.index u.k ≤ 1)
    (hx : w.small (u.x-c (-Complex.I*u.n))) :
    BoundedAt w (1-(w.index u.k:ℂ)) := by
  refine ⟨hx,?_,?_,?_⟩
  · convert w.speed_near.add (hx.mul (w.const (w.index u.k))) using 1
    rw [u.pn,rate,map_mul,map_mul,map_mul,map_neg,map_sub,map_one]
    ring
  · have hm := w.reg.add_mem hx.regular (w.const (-Complex.I*u.n))
    rw [sub_add_cancel] at hm
    have hf := w.reg.add_mem (w.div_const (w.reg.mul_mem
      (w.bounded_tilt hk ht hr hx) (w.reg.sub_mem hm (w.const (Complex.I*u.n)))) (u.n^2))
      (w.inv_K hk).regular
    convert w.div_const hf 2 using 1
    rw [F,map_mul,map_pow,map_ofNat]
    have hn := u.cn
    have h₂ := two_ne
    field_simp
    linear_combination u.K^2*c u.n^2*u.K⁻¹*ci_sq
  · have hm := w.reg.add_mem hx.regular (w.const (-Complex.I*u.n))
    rw [sub_add_cancel] at hm
    rw [G,u.pn]
    exact w.reg.add_mem (w.reg.pow_mem (w.reg.add_mem w.P_mem hm) _)
      (w.reg.pow_mem (w.Y_mem hk ht) _)

end QS.ClockCurve.Curve.EndPlace
