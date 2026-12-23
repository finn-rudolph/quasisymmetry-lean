module

public import QS.Lib.ClockCurveExclusionPullMap
public import QS.Lib.ClockCurveExclusionWaveParts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A rational chart is specified by just K,A and the sine components
of degrees one and two. Recover p by logarithmic differentiation,
Y by Riccati and both cosines by oscillator differentiation. -/

@[expose] public section

namespace QS.ClockCurve.Rational

open Pressure ActiveClock TaylorField LaurentSeries

noncomputable section

structure Data where
  K : Rat
  A : Rat
  b : Rat
  d : Rat

def jets (n τ : ℂ) (H : Data) : Jets :=
  let x := C₀ n * H.A/H.K
  { K := H.K
    x := x
    p := flow τ H.K/(2*H.K)+x
    Y := (flow τ x - x^2 - C₀ n^2*(1-H.K⁻¹^2))*H.K/(2*C₀ n)
    a := flow τ H.b/C₀ n
    b := H.b
    c₂ := flow τ H.d/(2*C₀ n)
    d := H.d }

structure Models (u : Curve) {τ : ℂ} {z : Ser} (h : Eigen τ z) (H : Data) : Prop where
  K : atPhase h H.K = u.K
  A : atPhase h H.A = u.A
  b : atPhase h H.b = u.sinMode 1 1
  d : atPhase h H.d = u.sinMode 2 2

namespace Models

variable {u : Curve} {τ : ℂ} {z : Ser} {h : Eigen τ z} {H : Data} (e : Models u h H)
include e

theorem x_eval : atPhase h (C₀ u.n*H.A/H.K) = u.x := by
  rw [map_div₀,map_mul,at_C,e.K,e.A,Curve.A,mul_div_cancel₀ _ u.cn,mul_div_cancel_left₀ _ u.nK]

theorem represents : Represents u h (jets u.n τ H) := by
  refine ⟨e.K,e.x_eval,?_,?_,?_,e.b,?_,e.d⟩
  · change atPhase h (flow τ H.K/(2*H.K)+C₀ u.n*H.A/H.K) = u.p
    rw [map_add,e.x_eval,map_div₀,map_mul,map_ofNat,at_D,e.K,u.DK,u.pn,
      mul_div_cancel_left₀ _ (mul_ne_zero two_ne u.nK)]
  · let x := C₀ u.n*H.A/H.K
    change atPhase h ((flow τ x - x^2 - C₀ u.n^2*(1-H.K⁻¹^2))*H.K/(2*C₀ u.n)) = u.Y
    rw [map_div₀,map_mul,map_sub,map_sub,at_D,map_pow,show atPhase h x = u.x from e.x_eval,
      map_mul,map_pow,at_C,map_sub,map_one,map_pow,map_inv₀,e.K,map_mul,map_ofNat,at_C,u.Dx]
    have hk := u.nK
    have hn := u.cn
    have h₂ := two_ne
    field_simp
    ring
  · change atPhase h (flow τ H.b/C₀ u.n) = u.cosMode 1 1
    have hd := (oscillator_D u.hr u.hs (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)).2
    rw [map_div₀,at_D,at_C,e.b,Curve.sinMode,hd,Nat.cast_one,one_mul]
    exact mul_div_cancel_left₀ _ u.cn
  · change atPhase h (flow τ H.d/(2*C₀ u.n)) = u.cosMode 2 2
    have hd := (oscillator_D u.hr u.hs (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)).2
    rw [map_div₀,at_D,map_mul,map_ofNat,at_C,e.d,Curve.sinMode,hd,Nat.cast_ofNat,map_mul,map_ofNat]
    exact mul_div_cancel_left₀ _ (mul_ne_zero two_ne u.cn)

theorem rows : Equations (params u) τ (jets u.n τ H) := e.represents.equations

end Models

end

end QS.ClockCurve.Rational
