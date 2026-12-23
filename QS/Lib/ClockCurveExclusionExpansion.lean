module

public import QS.Lib.ClockCurveExclusionChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The full-speed jet in the signed phase. An error of o(1) in the curvature suffices. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock

noncomputable section

variable (u : Curve)

def tilt := u.k * (u.x + c Complex.I * c u.n)
def scaledK := (c u.n * u.k)^2
def scaledG := c u.n^2 * u.G

theorem ci_sq : c Complex.I ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

theorem scaledF_eq :
    2*u.scaledF = u.tilt^2 - 2*c Complex.I * c u.n*u.k*u.tilt + c u.n^2*u.K⁻¹ := by
  have h : 2*u.scaledF = c u.n^2 * u.K + u.K*u.x^2 + c u.n^2*u.K⁻¹ := by
    have hn := u.cn
    have h₂ := two_ne
    have hk := u.nK
    unfold scaledF F
    field_simp
  rw [h, tilt, K]
  linear_combination u.k^2*c u.n^2*ci_sq

theorem scaledV_eq :
    2*u.scaledV = 4*u.scaledK - 4*u.scaledF + u.tilt^2 + c u.n^2*u.K⁻¹ := by
  have he : c u.n * u.A = u.K * u.x := mul_div_cancel₀ _ u.cn
  rw [scaledV, V, scaledK]
  have h := u.scaledF_eq
  unfold tilt scaledF K at *
  linear_combination h - 2*c u.n^2*u.k^2 * ci_sq + 2*c u.n*c Complex.I*he

structure Expansion {u : Curve} (v : EndPlace u) (r L t : ℂ) : Prop where
  hk : v.o u.k < 0
  spin : t^2 = u.g
  curvature : v.small (c u.n * u.k + c (t*r)*u.z + c (t*L))
  riccati : u.k * (u.tilt + c (2*Complex.I*t)) ∈ v.reg

namespace Expansion

variable {u} {v : EndPlace u} {r L t : ℂ} (h : Expansion v r L t)
include h

theorem regK : c u.n^2 * u.K⁻¹ ∈ v.reg := by
  rw [K, ← inv_pow]
  exact v.reg.mul_mem (v.reg.pow_mem (v.const _) _) (v.reg.pow_mem (v.inv_mem h.hk.le) _)

theorem regtilt : u.tilt ∈ v.reg := by
  have e := v.div_mem h.riccati h.hk.le
  rw [mul_div_cancel_left₀ _ u.nk] at e
  simpa only [add_sub_cancel_right] using v.reg.sub_mem e (v.const (2*Complex.I*t))

theorem regspeed : c u.n * u.k + c (t*r)*u.z ∈ v.reg := by
  simpa only [add_sub_cancel_right] using
    v.reg.sub_mem h.curvature.regular (v.const (t*L))

theorem f_top : u.scaledF - c (2*u.g*r)*u.z ∈ v.reg := by
  have e := v.reg.sub_mem (v.reg.add_mem (v.reg.pow_mem h.regtilt 2) h.regK)
    (v.reg.add_mem (v.reg.mul_mem (v.const (2*Complex.I*u.n)) h.riccati)
      (v.reg.mul_mem (v.const (4*t)) h.regspeed))
  have he : u.tilt^2 + c u.n^2 * u.K⁻¹ -
      (c (2*Complex.I*u.n) * (u.k * (u.tilt + c (2*Complex.I*t))) +
      c (4*t) * (c u.n * u.k + c (t*r)*u.z)) =
      2 * (u.scaledF - c (2*u.g*r)*u.z) := by
    rw [← h.spin]
    simp only [map_mul, map_ofNat, map_pow]
    linear_combination -u.scaledF_eq - 4*c t*c u.n*u.k*ci_sq
  rw [he] at e
  simpa only [map_ofNat, mul_div_cancel_left₀ _ two_ne] using v.div_const e 2

theorem k_top : TopTwo v.toPlace u.z u.scaledK (u.g*r^2) (2*u.g*L*r) := by
  have ha := h.curvature.mul (v.const (2*t*r))
  have hb := (v.small_inv v.pole).mul (v.reg.pow_mem h.regspeed 2)
  have hz := u.nz
  unfold TopTwo
  convert hb.sub ha using 1
  rw [← h.spin, scaledK]
  simp only [map_mul, map_ofNat, map_pow]
  field_simp
  ring

theorem full (h₀ : u.Coeff r L) : FullAt v r L := by
  refine ⟨h₀, h.f_top, ?_⟩
  have he := v.reg.sub_mem (v.reg.add_mem (v.reg.pow_mem h.regtilt 2) h.regK)
    (v.reg.mul_mem (ofNat_mem _ 4) h.f_top)
  have ht := h.k_top
  unfold TopTwo at *
  have hv := (v.small_inv v.pole).mul (v.div_const he 2)
  convert (ht.mul (ofNat_mem _ 2)).add hv using 1
  have hz := u.nz
  rw [S]
  simp only [map_mul, map_ofNat, map_pow, map_sub, map_one]
  have h₂ := two_ne
  field_simp
  linear_combination u.scaledV_eq

end Expansion

end

end QS.ClockCurve.Curve
