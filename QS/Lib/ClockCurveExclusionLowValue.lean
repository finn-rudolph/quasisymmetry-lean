module

public import QS.Lib.ClockCurveExclusionLow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Group the Q row in n²f, E, G and the first two derivatives of G. -/

@[expose] public section

namespace QS.ClockCurve.Low

open ActiveClock Cert RowLift LaurentSeries TaylorField

noncomputable section

variable {F : Type*} [Field F]

def grouped (K H n x p dp Y dY I pp D δ f E G G₁ G₂ : F) :=
  (2-D+2*δ)*f+(-3-6*δ)*n^2*K+(-6-8*δ+4*D)*n*Y-6*E+2*K*dp-2*pp+
  4*n*I-8*H*n*I*G+(-2*n^2+4*x*p+4*H*n*Y)*I^2+
  (2*n^2+8*H^2*n^2-4*x*p-12*H*n*Y)*G+
  (-2*x-8*p)*G₁+4*G₂+4*H*n*(dp*Y-p*dY)

theorem compact_val (y : ℕ → F) (ha : y 19 = 0) (hb : y 20 = 0) (hc : y 26 = 0) :
    compact.val y =
    grouped (y 0^2) (y 1^2) (y 2) (y 4) (y 5) (y 6) (y 12) (y 13) (y 35) (y 37)
      (2*y 25+y 37) (y 27-y 25) (y 2^2*(y 0^2+y 1^2)+y 0^2*y 4^2)
      (y 0^2*y 4*y 5+y 2*y 12) (y 5^2+y 12^2) (2*(y 5*y 6+y 12*y 13))
      (2*(y 6^2+y 5*y 7+y 13^2+y 12*y 14)) := by
  simp only [compact,Form.val,Form.sum,Form.sq,Form.prod,ha,hb,hc,grouped]
  push_cast
  ring

variable (u : Curve)

theorem f_id : c u.n^2*(u.K+(u.k⁻¹)^2)+u.K*u.x^2 = c u.n^2*u.f := by
  have hn := u.cn
  rw [Curve.f,Curve.F,mul_div_cancel₀ _ two_ne,inv_pow]
  change c u.n^2*(u.K+u.K⁻¹)+u.K*u.x^2 = _
  field_simp
  ring

theorem dg : derivative ℂ u.G =
    2*(u.p*derivative ℂ u.p + u.Y*derivative ℂ u.Y) := by
  rw [Curve.G,map_add,derivative_pow,derivative_pow]
  push_cast
  ring

theorem ddg : derivative ℂ (derivative ℂ u.G) =
    2*((derivative ℂ u.p)^2+u.p*derivative ℂ (derivative ℂ u.p)+
      (derivative ℂ u.Y)^2+u.Y*derivative ℂ (derivative ℂ u.Y)) := by
  rw [dg,two_mul,map_add,map_add,derivative_mul,derivative_mul]
  ring

theorem value (h : ¬ u.present 1 1) (hb : u.B = 0) :
    grouped u.K u.K⁻¹ (c u.n) u.x u.p (derivative ℂ u.p) u.Y (derivative ℂ u.Y)
      (c u.d.profiles.I₂) (c u.d.profiles.pp)
      (2*c (u.d.profiles.b 2 0) + c u.d.profiles.pp) (c u.Δ) (c u.n^2*u.f) u.cross
      u.G (derivative ℂ u.G) (derivative ℂ (derivative ℂ u.G)) = 0 := by
  have ha := inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h
  let y := jetVars u.d u.s
  have hB : y 26 = 0 := (show y 26 = c u.B from taylor_const _ _).trans (by rw [hb,map_zero])
  have hδ : y 27-y 25 = c u.Δ := by
    rw [show y 27 = c (u.d.profiles.b 0 2) from taylor_const _ _,
      show y 25 = c (u.d.profiles.b 2 0) from taylor_const _ _,← map_sub,Curve.Δ]
  have he := (compact_val y ha.1 ha.2 hB).symm.trans (pilot u)
  have hp (i : ℕ) (hi : i ≤ 6) : y (5+i) = (derivative ℂ)^[i] u.p := by
    rw [show y (5+i) = _ from jet_p _ _ i hi,Curve.p,Tilt.taylor_iter]
  have hy (i : ℕ) (hi : i ≤ 6) : y (12+i) = (derivative ℂ)^[i] u.Y := by
    rw [show y (12+i) = _ from jet_Y _ _ i hi,Curve.Y,Tilt.taylor_iter]
  rw [hδ,show y 25 = c (u.d.profiles.b 2 0) from taylor_const _ _,
    show y 1 = u.k⁻¹ from jet_k_inv u.hr u.hs,
    show y 2 = c u.n from jet_n _ _,show y 35 = c u.d.profiles.I₂ from taylor_const _ _,
    show y 37 = c u.d.profiles.pp from taylor_const _ _,show y 6 = _ from hp 1 (by decide),
    show y 7 = _ from hp 2 (by decide),show y 13 = _ from hy 1 (by decide),
    show y 14 = _ from hy 2 (by decide)] at he
  rw [ddg,dg,← f_id,Curve.K,← inv_pow]
  exact he

theorem important (h : u.Slow) :
    grouped u.K u.K⁻¹ (c u.n) u.x u.p (derivative ℂ u.p) u.Y (derivative ℂ u.Y)
      (c u.d.profiles.I₂) (c u.d.profiles.pp) (5-c u.d₀) (3/2) (c u.n^2*u.f) u.cross
      u.G (derivative ℂ u.G) (derivative ℂ (derivative ℂ u.G)) = 0 := by
  have hD : 2*c (u.d.profiles.b 2 0)+c u.d.profiles.pp = 5-c u.d₀ := by
    rw [← map_ofNat c 2,← map_mul,← map_add,← map_ofNat c 5,← map_sub]
    congr 1
    have hh := h.1.2.2.1
    unfold Curve.d₀
    unfold Curve.Δ at hh
    linear_combination 2*hh
  have he := value u h.2.1.1 h.1.1
  rw [hD,h.1.2.2.1,map_div₀,map_ofNat,map_ofNat] at he
  exact he

end

end QS.ClockCurve.Low
