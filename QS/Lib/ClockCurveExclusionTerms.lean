module

public import QS.Lib.ClockCurveExclusionWave
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The conjugate factor of V determines the mixed principal part from the first two terms of K,
without differentiating a separate expansion of x. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def scaledA := c u.n^2*u.A
def topF (r : ℂ) := c (2*u.g*r)*u.z
def topA (r L : ℂ) := -c Complex.I*(u.topK r L-u.topF r)

theorem scaledA_eq : u.scaledA = -c Complex.I * (u.scaledK-u.scaledF-laurentConj u.scaledV) := by
  rw [scaledA,scaledK,scaledF,scaledV,map_mul laurentConj,map_pow,u.cn',u.cV,K]
  linear_combination c u.n^2*u.A * ci_sq

theorem E_z : u.z ∈ u.E := u.mem_E.mpr (algebraic_of_mem (mem_adjoin_simple_self _ _))

theorem E_K : u.scaledK ∈ u.E :=
  pow_mem (mul_mem (C_mem _ _) u.state.1) _

theorem E_F : u.scaledF ∈ u.E := by
  have hk : u.K ∈ u.E := pow_mem u.state.1 2
  exact mul_mem (pow_mem (C_mem _ _) _) (div_mem (add_mem (mul_mem hk (add_mem (one_mem _)
    (div_mem (pow_mem u.state.2.2.2.1 2) (pow_mem (C_mem u.E u.n) 2)))) (inv_mem hk)) (ofNat_mem _ 2))

theorem E_A : u.scaledA ∈ u.E :=
  mul_mem (pow_mem (C_mem _ _) _) (div_mem (mul_mem (pow_mem u.state.1 2)
    u.state.2.2.2.1) (C_mem _ _))

theorem E_topK (r L : ℂ) : u.topK r L ∈ u.E :=
  add_mem (mul_mem (C_mem _ _) (pow_mem u.E_z 2)) (mul_mem (C_mem _ _) u.E_z)

theorem E_topF (r : ℂ) : u.topF r ∈ u.E := mul_mem (C_mem _ _) u.E_z

theorem E_topA (r L : ℂ) : u.topA r L ∈ u.E :=
  mul_mem (neg_mem (C_mem _ _)) (sub_mem (u.E_topK r L) (u.E_topF r))

theorem D_topK (r L : ℂ) :
    derivative ℂ (u.topK r L) = c (Complex.I*u.n)*(2*u.topK r L-c L*u.topF r) := by
  rw [topK,topF,map_add,derivative_mul,derivative_C,derivative_pow,derivative_mul,
    derivative_C,u.Dz]
  simp only [map_mul,map_pow,map_ofNat,Nat.cast_one,pow_one]
  ring

theorem D_topF (r : ℂ) :
    derivative ℂ (u.topF r) = c (Complex.I*u.n)*u.topF r := by
  rw [topF,derivative_mul,derivative_C,u.Dz]
  ring

theorem D_topA (r L : ℂ) :
    derivative ℂ (u.topA r L) = c u.n*(2*u.topK r L-(c L+1)*u.topF r) := by
  rw [topA,derivative_mul,map_neg,derivative_C,map_sub,u.D_topK,u.D_topF,map_mul]
  linear_combination -c u.n*(2*u.topK r L-(c L+1)*u.topF r)*ci_sq

variable {u} {p : EndPlace u} {r L : ℂ}

theorem FullAt.partner (h : FullAt p r L) :
    p.small (laurentConj u.scaledV - c (2*u.g)) := by
  have hg := h.ng
  have hr := h.nr
  have hv := h.v_top.partner p.pole u.nz
    (mul_ne_zero (mul_ne_zero two_ne_zero hg) (pow_ne_zero _ hr))
    h.f_top (N := u.n^4) (by rw [map_pow]; exact u.scaled_product)
  rw [show (2*u.g*r)^2/(2*u.g*r^2) = 2*u.g by field_simp] at hv
  simpa only [inv_mul_cancel_left₀ u.nz,
    ] using
    (p.small_inv p.pole).mul (show u.z*(laurentConj u.scaledV-c (2*u.g)) ∈ p.reg by
      rw [mul_comm]; exact hv)

theorem IntegralTop.angle (h : IntegralTop p r L) (hc : FullAt p r L) :
    u.scaledA - u.topA r L ∈ p.reg := by
  have hp := p.reg.add_mem hc.partner.regular (p.const (2*u.g))
  rw [sub_add_cancel] at hp
  have h₀ := p.reg.mul_mem (p.reg.neg_mem (p.const Complex.I))
    (p.reg.sub_mem (p.reg.sub_mem h.1 hc.f_top) hp)
  rw [u.scaledA_eq,topA,topF]
  convert h₀ using 1
  ring

end

end QS.ClockCurve.Curve
