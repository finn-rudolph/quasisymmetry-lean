module

public import QS.Lib.ClockCurveExclusionSlowPoly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The slow orbit satisfies the rational formulas for p, x,
the cross term and G by the scalar Riccati row. -/

@[expose] public section

namespace QS.ClockCurve.Low

open LaurentSeries TaylorField

structure Model (u : Curve) (a v m : ℂ) (t Z : Ser) : Prop extends
    u.Orbit (-2/3) a v m t Z where
  scale : u.n^2 = -9*a

variable {u : Curve} {a v m : ℂ} {t Z : Ser} (h : Model u a v m t Z)

namespace Model

include h

theorem ha : c a ≠ 0 := (map_ne_zero c).mpr h.na

theorem hn : c u.n^2 = -9*c a := by
  rw [← map_pow,h.scale,map_mul,map_neg,map_ofNat]

theorem hA : c a^2 = A (c m) (c v) := by
  rw [← map_pow,h.quad,map_mul,map_mul,map_pow,map_sub,map_one,A]

theorem hs : derivative ℂ t = c u.n*r*Z := by
  rw [h.speed,map_mul,map_div₀,map_neg,map_ofNat,map_ofNat,r]

theorem hr : derivative ℂ Z = c u.n*r*(1-2*t)/2 := by
  have he := h.rate
  rw [map_mul,map_div₀,map_neg,map_ofNat,map_ofNat] at he
  unfold r
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  linear_combination he/2

theorem hk : u.K = L (c m) (c v) t/c a := by
  rw [eq_div_iff h.ha,mul_comm,h.shape,L]

theorem hf : u.f = f (c m) (c v) t/c a := by
  rw [eq_div_iff h.ha,mul_comm,Curve.f,h.mean,f]

theorem hp : u.p = c u.n*P (c v) t*Z/L (c m) (c v) t := by
  rw [eq_div_iff (show L (c m) (c v) t ≠ 0 from h.toOrbit.denom),mul_comm,L,h.toOrbit.p_eq,
    map_div₀,map_neg,map_ofNat,map_ofNat,P]
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  ring

theorem hDA : c a * derivative ℂ u.A =
    c u.n*r*(q (c m) t + X (c v) t*(1-2*t)/2) := by
  have he := congrArg (derivative ℂ) h.angle
  rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_mul,map_sub,
    derivative_C,h.hs,h.hr] at he
  rw [he,X,q,← h.circle]
  ring

theorem he : u.cross = -9*E (c m) (c v) t := by
  apply mul_left_cancel₀ h.ha
  have h₁ : 2*c a*u.cross =
      c u.n^2*(r*(q (c m) t+X (c v) t*(1-2*t)/2)+f (c m) (c v) t-2*L (c m) (c v) t) := by
    rw [L,f,← h.shape,← h.mean]
    have h₀ := u.cross_eq
    unfold Curve.f at h₀
    linear_combination c a*h₀ + c u.n*h.hDA
  rw [h.hn] at h₁
  unfold E
  unfold r q X f L at h₁
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  linear_combination h₁/2

theorem hy : u.Y = c u.n*T (c m) (c v) t/(c a*L (c m) (c v) t) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hn := u.cn
  have ha := h.ha
  have hl : L (c m) (c v) t ≠ 0 := h.toOrbit.denom
  have hx : u.x = c u.n*(X (c v) t*Z)/L (c m) (c v) t := h.toOrbit.x_eq
  have hz : Z^2 = q (c m) t := h.circle
  have h₁ := h.he
  rw [Curve.cross,h.hk,h.hp,hx] at h₁
  field_simp at h₁ ⊢
  ring_nf at h₁ ⊢
  simp only [h.hn,hz] at h₁
  apply mul_left_cancel₀ hn
  linear_combination h₁ - 9*c a*E_eq (c m) (c v) t - T (c m) (c v) t*h.hn

theorem hg : u.G = -9/c a*G (c m) (c v) t := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ha := h.ha
  have hl : L (c m) (c v) t ≠ 0 := h.toOrbit.denom
  have hz : Z^2 = q (c m) t := h.circle
  have h₁ := G_eq (c m) (c v) t
  rw [← h.hA] at h₁
  rw [Curve.G,h.hp,h.hy]
  field_simp
  ring_nf
  simp only [h.hn,hz]
  linear_combination 9*c a*h₁

end Model

end QS.ClockCurve.Low
