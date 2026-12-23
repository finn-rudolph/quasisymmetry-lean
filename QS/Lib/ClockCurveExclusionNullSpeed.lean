module

public import QS.Lib.ClockCurveExclusionLowValue
public import QS.Lib.ClockCurveExclusionOrdinary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! A short alternative to the bilinear test at a weak zero.
If p vanishes identically and G=gK with g nonzero, the polar term of Q
has coefficient 4gn² at every zero of K where f is regular. -/

@[expose] public section

namespace QS.ClockCurve.Low

open LaurentSeries TaylorField ActiveClock

noncomputable section

def leftover {F : Type*} [Field F] (K n Y I pp D δ f g : F) :=
  (2-D+2*δ)*(n^2*f)+(-3-6*δ)*n^2*K+(-6-8*δ+4*D)*n*Y-6*n*Y-2*pp+
    4*n*I-8*n*I*g-2*n^2*I^2+2*n^2*g*K-12*n*Y*g+
    4*g*n^2*(f-K)+4*g*(-4*n*Y+2*n^2*(f-2*K))

private theorem leading {F : Type*} [Field F] (K A n x Y dY I pp D δ f g : F)
    (hk : K ≠ 0) (ha : K*x = n*A) (hf : K*f = K^2+A^2+1)
    (hq : grouped K K⁻¹ n x 0 0 Y dY I pp D δ (n^2*f) (n*Y)
      (g*K) (g*(-2*n*A)) (g*(-4*n*Y+2*n^2*(f-2*K))) = 0) :
    4*g*n^2 = K*(-leftover K n Y I pp D δ f g) - Y*(4*n*I^2) := by
  unfold grouped at hq
  unfold leftover
  have he := congrArg (K * ·) hq
  simp only [zero_mul,mul_zero,add_zero,sub_zero] at he
  field_simp at he
  linear_combination he - 4*g*n*A*ha + 4*g*n^2*hf

variable {w : Place}

private theorem regular {K Y f : Ser} (hK : K ∈ w.reg) (hy : Y ∈ w.reg)
    (hf : f ∈ w.reg) (n I pp D δ g : ℂ) :
    leftover K (c n) Y (c I) (c pp) (c D) (c δ) f (c g) ∈ w.reg := by
  unfold leftover
  repeat' first | assumption | apply w.reg.add_mem | apply w.reg.sub_mem | apply w.reg.mul_mem |
    apply w.reg.neg_mem | apply w.const

theorem null_excluded {u : Curve} (ha : ¬ u.present 1 1) (hb : u.B = 0)
    (hp : u.p = 0) (hK : w.small u.K) (hf : u.f ∈ w.reg)
    {g : ℂ} (hg : g ≠ 0) (he : u.G = c g*u.K) : False := by
  have hn := u.cn
  have hc : u.cross = c u.n*u.Y := by rw [Curve.cross,hp,mul_zero,zero_add]
  have hd : derivative ℂ u.K = -2*c u.n*u.A := by
    rw [u.speed_form,hp]; ring
  have ht : derivative ℂ (derivative ℂ u.K) =
      -4*c u.n*u.Y+2*c u.n^2*(u.f-2*u.K) := by
    rw [hd,← map_ofNat c 2,← map_neg c,← map_mul c,derivative_mul,derivative_C,
      map_mul,map_neg,map_ofNat]
    have hz := u.cross_eq
    rw [hc] at hz
    linear_combination 2*hz
  have hq := value u ha hb
  rw [hp,map_zero,hc,he,derivative_mul,derivative_C,zero_mul,zero_add,derivative_mul,
    derivative_C,zero_mul,zero_add,ht,hd] at hq
  have hA : u.K*u.x = c u.n*u.A := by rw [Curve.A,mul_div_cancel₀ _ hn]
  have hF : u.K*u.f = u.K^2+u.A^2+1 := by
    rw [Curve.f,← mul_assoc,mul_comm u.K]; exact u.F_id
  have hs : w.small u.Y := by
    rw [Curve.G,hp,zero_pow (by decide : 2 ≠ 0),zero_add,pow_two,mul_comm (c g)] at he
    have hh := hK.mul (w.const g)
    rw [← he] at hh
    exact hh.factor.elim id id
  let D : ℂ := 2*u.d.profiles.b 2 0+u.d.profiles.pp
  have hD : c D = 2*c (u.d.profiles.b 2 0)+c u.d.profiles.pp := by
    unfold D
    rw [map_add,map_mul,map_ofNat]
  rw [← hD] at hq
  have hl := leading _ _ _ _ _ _ _ _ _ _ _ _ u.nK hA hF hq
  have hh := (hK.mul (w.reg.neg_mem (regular hK.regular hs.regular hf u.n u.d.profiles.I₂
    u.d.profiles.pp D u.Δ g))).sub (hs.mul (w.const (4*u.n*(u.d.profiles.I₂:ℂ)^2)))
  rw [map_mul,map_mul,map_ofNat,map_pow,← hl,← map_ofNat c 4,← map_pow,← map_mul,
    ← map_mul] at hh
  exact mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hg)
    (pow_ne_zero 2 u.nn) hh.const_zero

end

end QS.ClockCurve.Low
