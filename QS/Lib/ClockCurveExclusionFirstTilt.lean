module

public import QS.Lib.ClockCurveExclusionFirstSpeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! First correction in the full-speed chart from Riccati.
Apply scalar nonresonance twice, at leading speeds −1 and 0. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock IntermediateField

variable {u : Curve}

theorem tilt_E (u : Curve) : u.tilt ∈ u.E :=
  mul_mem u.state.1 (add_mem u.state.2.2.2.1 (mul_mem (C_mem _ _) (C_mem _ _)))

theorem tilt_D (u : Curve) :
    derivative ℂ u.tilt = (u.P+u.x-c Complex.I*c u.n)*u.tilt +
      2*c u.n*(u.Y/u.k) - c u.n^2*(u.k⁻¹)^3 := by
  rw [tilt,derivative_mul,map_add,← map_mul c Complex.I u.n,derivative_C,
    map_mul,u.Dx,P,K]
  have hk := u.nk
  field_simp
  linear_combination u.k^4*c u.n^2*ci_sq

namespace EndPlace

variable (w : EndPlace u) {t : ℂ}

theorem speed_one (hk : w.o u.k = w.o u.z) :
    w.small (u.P-c (Complex.I*u.n)) := by
  simpa only [index,hk,div_self w.pole.ne,rate,Rat.cast_one,mul_one] using w.speed_near

theorem reg_tilt (hk : w.o u.k = w.o u.z)
    (hx : w.small (u.x-c (-Complex.I*u.n))) (hy : u.Y-c t*u.k ∈ w.reg) :
    u.tilt ∈ w.reg := by
  have hl := show w.o u.k < 0 from hk.trans_lt w.pole
  apply w.no_resonance (a := u.tilt) (b := u.P+u.x-c Complex.I*c u.n) (s := -1)
    (by decide) u.tilt_E
  · convert (w.speed_one hk).add hx using 1
    simp only [rate,map_mul,map_neg,Rat.cast_neg,Rat.cast_one,map_one]
    ring
  have hr := w.reg.add_mem (w.div_mem hy hl.le) (w.const t)
  rw [sub_div,mul_div_cancel_right₀ _ u.nk,sub_add_cancel] at hr
  rw [u.tilt_D,sub_right_comm,add_sub_cancel_left]
  exact w.reg.sub_mem (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 2) (w.const _)) hr)
    (w.reg.mul_mem (w.reg.pow_mem (w.const _) _) (w.reg.pow_mem (w.inv_mem hl.le) _))

theorem reg_first (hk : w.o u.k = w.o u.z)
    (hx : w.small (u.x-c (-Complex.I*u.n))) (hy : u.Y-c t*u.k ∈ w.reg)
    (hp : u.firstSpeed ∈ w.reg) :
    u.k*(u.tilt+c (2*Complex.I*t)) ∈ w.reg := by
  have hl := show w.o u.k < 0 from hk.trans_lt w.pole
  have ht := w.reg_tilt hk hx hy
  apply w.no_resonance (b := 2*u.P+u.x-c Complex.I*c u.n) (s := 0)
    le_rfl (mul_mem u.state.1 (add_mem u.tilt_E (C_mem _ _)))
  · convert ((w.speed_one hk).mul (ofNat_mem w.reg 2)).add hx using 1
    simp only [rate,map_mul,map_neg,Rat.cast_zero,mul_zero,map_zero]
    ring
  have he := w.reg.sub_mem
    (w.reg.sub_mem (w.reg.mul_mem (w.const (2*u.n)) hy)
      (w.reg.mul_mem (w.const (u.n^2)) (w.inv_K hl).regular))
    (w.reg.mul_mem (w.const (2*Complex.I*t)) (w.reg.add_mem hp ht))
  convert he using 1
  rw [derivative_mul,map_add,u.tilt_D,derivative_C,firstSpeed]
  have hn : derivative ℂ u.k = u.P*u.k := by rw [P,div_mul_cancel₀ _ u.nk]
  rw [hn]
  simp only [map_mul,map_pow,map_ofNat,K,tilt]
  have hn' := u.nk
  field_simp
  linear_combination 2*c u.n*c t*u.k^3*ci_sq

theorem expand {t : ℂ} (hk : w.o u.k = w.o u.z)
    (ht : t^2 = u.g) (hg : u.g ≠ 0) (hx : w.small (u.x-c (-Complex.I*u.n)))
    (hy : u.Y-c t*u.k ∈ w.reg) (hp : u.firstSpeed ∈ w.reg) :
    ∃ r L, r ≠ 0 ∧ Expansion w r L t := by
  have hn : t ≠ 0 := fun he => hg (by rw [← ht,he]; ring)
  obtain ⟨κ,hκ,hk'⟩ := w.leading_k hk
  obtain ⟨L,hL⟩ := w.correction_k hk' hn hp
  exact ⟨_,L,div_ne_zero (mul_ne_zero (neg_ne_zero.mpr u.nn) hκ) hn,
    hk.trans_lt w.pole,ht,hL,w.reg_first hk hx hy hp⟩

end EndPlace

end QS.ClockCurve.Curve
