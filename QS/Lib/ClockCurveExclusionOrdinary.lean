module

public import QS.Lib.ClockCurveExclusionSpinEnd
public import QS.Lib.ClockCurveExclusionZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Ordinary places with the first pair absent. The strong zero estimate q=O(K) gives a regular
derivative by Riccati. At a weak zero, only G=O(K) and bounded p,Y will be needed. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField ActiveClock

variable {u : Curve} {w : Place} {j : ℂ}

structure ZeroOrd (u : Curve) (w : Place) (j : ℂ) : Prop where
  zero : 0 < w.o u.k
  sq : j^2 = -1
  tilt : u.shift j ∈ w.reg
  scaled : u.K*u.p ∈ w.reg
  choice : (u.p-c j*u.Y)/u.K ∈ w.reg ∨
    (u.p ∈ w.reg ∧ u.Y ∈ w.reg ∧ u.G/u.K ∈ w.reg)

def FiniteOrd (u : Curve) := ∀ w : Place, w.o u.z = 0 → 0 ≤ w.o u.k →
  (w.o u.k = 0 ∧ u.x ∈ w.reg ∧ u.p ∈ w.reg ∧ u.Y ∈ w.reg) ∨
  ∃ j, ZeroOrd u w j

structure Control (u : Curve) (w : Place) : Prop where
  rate : derivative ℂ u.K ∈ w.reg
  mixed : u.cross ∈ w.reg
  slope : derivative ℂ u.f ∈ w.reg ∨ (w.small u.K ∧ u.p ∈ w.reg ∧ u.G/u.K ∈ w.reg)

theorem speed_form (u : Curve) : derivative ℂ u.K = 2*u.K*u.p-2*c u.n*u.A := by
  have hn := u.cn
  rw [u.DK,u.pn,A]
  field_simp
  ring

theorem slope_form (u : Curve) :
    u.K*derivative ℂ u.f = 4*u.A*u.cross/c u.n - 2*u.K*(u.f-2*u.K)*u.p := by
  have h₀ : u.K*u.f = u.K^2+u.A^2+1 := by rw [f,← mul_assoc,mul_comm u.K]; exact u.F_id
  have he := congrArg (derivative ℂ) h₀
  rw [derivative_mul,map_add,map_add,derivative_pow,derivative_pow,derivative_one,
    u.speed_form] at he
  push_cast at he
  apply mul_left_cancel₀ u.cn
  rw [mul_sub (c u.n),mul_div_cancel₀ _ u.cn]
  linear_combination c u.n*he - 2*u.A*u.cross_eq

theorem unit_control (hu : w.o u.k = 0) (hx : u.x ∈ w.reg)
    (hp : u.p ∈ w.reg) (hy : u.Y ∈ w.reg) (hf : u.f ∈ w.reg) : Control u w := by
  have hk : u.K ∈ w.reg := w.reg.pow_mem (show u.k ∈ w.reg from Or.inr hu.ge) _
  have hi : u.K⁻¹ ∈ w.reg := by rw [K,← inv_pow]; exact w.reg.pow_mem (w.inv_mem hu.le) _
  have ha := w.div_const (w.reg.mul_mem hk hx) u.n
  have hc : u.cross ∈ w.reg := w.reg.add_mem (w.reg.mul_mem (w.reg.mul_mem hk hx) hp)
    (w.reg.mul_mem (w.const _) hy)
  refine ⟨?_,hc,Or.inl ?_⟩
  · rw [u.speed_form]
    exact w.reg.sub_mem (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 2) hk) hp)
      (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 2) (w.const _)) ha)
  · have hg := w.reg.sub_mem (w.div_const
      (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 4) ha) hc) u.n)
      (w.reg.mul_mem (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 2) hk)
        (w.reg.sub_mem hf (w.reg.mul_mem (ofNat_mem _ 2) hk))) hp)
    change 4*u.A*u.cross/c u.n-2*u.K*(u.f-2*u.K)*u.p ∈ w.reg at hg
    rw [← u.slope_form] at hg
    simpa only [inv_mul_cancel_left₀ u.nK] using w.reg.mul_mem hi hg

theorem shifted_f (u : Curve) (hj : j^2 = -1) :
    c u.n^2*u.f = 2*c j*c u.n*u.shift j + u.K*((u.shift j)^2+c u.n^2) := by
  have hn := u.cn
  have hk := u.nK
  have h₂ := two_ne
  have he : c j^2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
  rw [shift,map_mul,f,F]
  field_simp
  linear_combination (c u.n^2)*he

theorem shifted_rate (u : Curve) (hj : j^2 = -1) :
    derivative ℂ (u.shift j) = u.shift j^2+c u.n^2+2*c j*c u.n*((u.p-c j*u.Y)/u.K) := by
  have he : c j^2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
  apply mul_left_cancel₀ u.nK
  have hc := u.shift_eq hj
  have ha : u.T+c j*(u.shift j+u.P) = c j*(u.p-c j*u.Y) := by
    rw [u.pn,u.Yn,shift,map_mul]
    have hk := u.nK
    field_simp
    linear_combination u.K*u.T*he
  rw [ha] at hc
  rw [mul_add,mul_left_comm u.K (2*c j*c u.n),mul_div_cancel₀ _ u.nK]
  linear_combination -hc

namespace ZeroOrd

variable (h : ZeroOrd u w j)
include h

theorem low : w.small u.K := by
  rw [K,pow_two]
  exact (show w.small u.k from Or.inr h.zero).mul (show u.k ∈ w.reg from Or.inr h.zero.le)

theorem dk : derivative ℂ u.K ∈ w.reg := by
  have he : derivative ℂ u.K = 2*(u.K*u.p-(u.K*u.shift j+c (j*u.n))) := by
    rw [u.DK,u.pn,shift,mul_sub u.K u.x,mul_div_cancel₀ _ u.nK]
    ring
  rw [he]
  exact w.reg.mul_mem (ofNat_mem _ 2) (w.reg.sub_mem h.scaled
    (w.reg.add_mem (w.reg.mul_mem h.low.regular h.tilt) (w.const _)))

theorem cross (hq : (u.p-c j*u.Y)/u.K ∈ w.reg) : u.cross ∈ w.reg := by
  have hr := w.reg.add_mem (w.reg.mul_mem h.scaled h.tilt)
    (w.reg.mul_mem (w.const (j*u.n)) (w.reg.mul_mem h.low.regular hq))
  convert hr using 1
  have he : c j^2 = -1 := by rw [← map_pow,h.sq,map_neg,map_one]
  rw [Curve.cross,shift,mul_div_cancel₀ _ u.nK,map_mul]
  have hk := u.nK
  field_simp
  linear_combination c u.n*u.Y*he

theorem df (hq : (u.p-c j*u.Y)/u.K ∈ w.reg) : derivative ℂ u.f ∈ w.reg := by
  have hn := w.const u.n
  have h₂ := ofNat_mem w.reg 2
  have ht := w.reg.mul_mem (w.reg.mul_mem h₂ (w.const j)) hn
  have hs : derivative ℂ (u.shift j) ∈ w.reg := by
    rw [u.shifted_rate h.sq]
    exact w.reg.add_mem (w.reg.add_mem (w.reg.pow_mem h.tilt _) (w.reg.pow_mem hn _))
      (w.reg.mul_mem ht hq)
  have he := congrArg (derivative ℂ) (u.shifted_f h.sq)
  rw [← map_pow c,← map_ofNat c 2,← map_mul c,← map_mul c,
    derivative_mul,derivative_C,zero_mul,zero_add,map_add,derivative_mul,derivative_C,
    zero_mul,zero_add,derivative_mul,map_add,derivative_pow,derivative_C,add_zero] at he
  have hb := w.reg.add_mem (w.reg.mul_mem (w.const (2*j*u.n)) hs)
    (w.reg.add_mem (w.reg.mul_mem h.dk (w.reg.add_mem (w.reg.pow_mem h.tilt 2)
      (w.const (u.n^2)))) (w.reg.mul_mem h.low.regular
      (w.reg.mul_mem (w.reg.mul_mem h₂ h.tilt) hs)))
  norm_num only [Nat.cast_one,pow_one,one_add_one_eq_two] at he
  rw [← he] at hb
  have hn : c (u.n^2) ≠ 0 := (map_ne_zero c).mpr (pow_ne_zero 2 u.nn)
  have hh := w.div_const hb (u.n^2)
  rw [mul_div_cancel_left₀ _ hn] at hh
  exact hh

theorem control : Control u w := by
  rcases h.choice with hq | ⟨hp,hy,hg⟩
  · exact ⟨h.dk,h.cross hq,Or.inl (h.df hq)⟩
  refine ⟨h.dk,?_,Or.inr ⟨h.low,hp,hg⟩⟩
  have hx := w.reg.add_mem (w.reg.mul_mem h.low.regular h.tilt) (w.const (j*u.n))
  rw [shift,mul_sub,mul_div_cancel₀ _ u.nK,sub_add_cancel] at hx
  exact w.reg.add_mem (w.reg.mul_mem hx hp) (w.reg.mul_mem (w.const _) hy)

end ZeroOrd

theorem FiniteOrd.control (h : u.FiniteOrd) (hp : u.NoPole) (ho : u.Clean)
    (w : Place) (hw : w.o u.z = 0) : Control u w := by
  rcases h w hw (hp w hw) with ⟨hu,hx,hp',hy⟩ | ⟨_,hz⟩
  · exact unit_control hu hx hp' hy (w.reg.mul_mem (ofNat_mem w.reg 2) (ho.2 w hw))
  exact hz.control

end QS.ClockCurve.Curve
