module

public import QS.Lib.ClockSpinFull
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Read both affine constants from the second coefficients.
Here b is the constant of G and a that of the cross term. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock

variable {u : Curve} {w : EndPlace u} {L r t l T M a b : ℂ}

theorem Two.same {x y : Ser} {a b d e f g : ℂ}
    (h : Two w x a b d) (v : Two w y e f g) (hk : w.o u.k < 0)
    (he : x = y) : d = g := by
  have hh := h.sub v
  rw [he,sub_self] at hh
  exact sub_eq_zero.mp (hh.coeff hk)

namespace SpinJet.Second

variable {z : Params u}

theorem F (h : Second w z) :
    Two w (2*u.scaledF*u.k⁻¹*u.k⁻¹) 0 (-2*u.n*z.t*z.X) (-2*z.l-z.t^2*z.X^2) := by
  have hv := Two.const w (u.n^2)
  have hi := (((hv.step h.pole).step h.pole).step h.pole).step h.pole
  have hn := u.nn
  convert (hv.add (h.x.mul h.pole h.x)).add hi using 1
  · have hk := u.nk
    have h₀ := u.cn
    have h₂ := two_ne
    rw [scaledF,Curve.F,K,map_pow]
    field_simp
  · linear_combination -u.n^2 * h.base.1
  · linear_combination -2*u.n*z.t*z.X * h.base.1
  · field_simp
    linear_combination -(2*z.l+z.t^2*z.X^2)*h.base.1

variable (h : Second w (full u L t l T M)) (ht : t^2 = u.g)
include h ht

theorem residue_F (he : Expansion w r L t) :
    w.small (u.errF r (2*u.g*(L-1)-l)) := by
  have hf := h.F
  change w.small (((2*u.scaledF*u.k⁻¹*u.k⁻¹-c 0)*u.k-c (-2*u.n*t*2))*u.k-
    c (-2*l-t^2*2^2)) at hf
  rw [map_zero,sub_zero,mul_assoc _ u.k⁻¹ u.k,inv_mul_cancel₀ u.nk,mul_one,
    sub_mul,mul_assoc _ u.k⁻¹ u.k,inv_mul_cancel₀ u.nk,mul_one] at hf
  apply Higher.cancel w.law ((map_ne_zero c).mpr (two_ne_zero : (2:ℂ) ≠ 0))
    (w.trivial 2 two_ne_zero)
  have hh := hf.sub (he.curvature.mul (w.const (4*t)))
  unfold Place.small at hh
  convert hh using 1
  simp only [errF,topF,← ht,map_mul,map_sub,map_neg,map_one,map_ofNat,map_pow]
  ring

theorem affine_E (he : u.defectE L = c a) :
    -T-u.g+(1-L)*l/2 = a := by
  have hk := h.pole
  have hv := (h.x.mul hk h.p).add ((Two.const w u.n).mul hk (h.Y.step hk))
  have ha := ((Two.const w 4).mul hk hv).sub ((Two.const w (1-L)).mul hk h.F)
  have hb := ((Two.const w (4*a)).step hk).step hk
  have eq := ha.same hb hk (by
    have hn := u.nk
    rw [map_mul,map_ofNat,map_sub,map_one,← he,defectE,cross,K]
    simp only [map_div₀,map_sub,map_ofNat,map_one]
    have h₂ := two_ne
    field_simp
    ring)
  simp only [full,sub_self,mul_zero,zero_mul,add_zero] at eq
  have hn := u.nn
  rw [← ht]
  field_simp at eq
  linear_combination eq/4 - (T+2*t^2*(2-L))*Complex.I_sq

theorem affine_G (he : u.defectG L = c b) :
    2*u.g*M-u.g*(2-L)*l+u.g^2*(2-L)^2-2*u.g^2*(2-L) = u.n^2*b := by
  have hk := h.pole
  have hv := (((h.p.step hk).mul hk (h.p.step hk)).add (h.Y.mul hk h.Y)).sub
    (Two.const w u.g)
  have ha := ((Two.const w (2*u.n^2)).mul hk hv).sub
    ((Two.const w (u.g*(L-2))).mul hk h.F)
  have hb := ((Two.const w (2*u.n^2*b)).step hk).step hk
  have eq := ha.same hb hk (by
    have hn := u.nk
    have hn' := u.cn
    rw [map_mul c _ b,← he,defectG,Curve.G,K,scaledF]
    simp only [map_pow,map_mul,map_ofNat,map_sub]
    field_simp)
  simp only [full,sub_self,mul_zero,zero_mul,zero_add,add_zero] at eq
  have hn := u.nn
  rw [← ht] at eq ⊢
  field_simp at eq
  linear_combination eq

end SpinJet.Second

end QS.ClockCurve.Curve
