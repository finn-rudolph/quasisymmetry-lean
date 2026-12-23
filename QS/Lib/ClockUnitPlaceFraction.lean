module

public import QS.Lib.ClockUnitPlaceLayer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! No fractional corrections before s. At m=1/2 use M in place of Q. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

theorem fractional {m : ℚ} {Y V : ℂ} (lo : 0 < m) (hi : m < 1)
    (Q : (m+2:ℂ)*(2*m-1)*(Y+4*V) = 0)
    (C : -3*Y*(2*(m:ℂ)^3+9*m^2-12*m+8) + 12*V*(2*(m:ℂ)^3-19*m^2-26*m+76) = 0)
    (M : -Y*(24*(m:ℂ)^3+293*m^2-78*m+64) - 4*V*(12*(m:ℂ)^3+611*m^2+378*m-1754) = 0) :
    Y = 0 ∧ V = 0 := by
  by_cases hm : m = 1/2
  · subst m
    push_cast at C M
    have hv : V = 0 := by linear_combination (M-15*C/2)/378
    exact ⟨by linear_combination (-2*C+1404*hv)/27,hv⟩
  have hn : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (show m+2 ≠ 0 by linarith)
  have he : 2*(m:ℂ)-1 ≠ 0 := by exact_mod_cast (show 2*m-1 ≠ 0 by intro hz; apply hm; linarith)
  have hy := (mul_eq_zero.mp Q).resolve_left (mul_ne_zero hn he)
  have hz : 24*((m:ℂ)-2)*(m+3)*(2*m-7)*V = 0 := by
    linear_combination C + 3*(2*(m:ℂ)^3+9*m^2-12*m+8)*hy
  have h₁ : (m:ℂ)-2 ≠ 0 := by exact_mod_cast (show m-2 ≠ 0 by linarith)
  have h₂ : (m:ℂ)+3 ≠ 0 := by exact_mod_cast (show m+3 ≠ 0 by linarith)
  have h₃ : 2*(m:ℂ)-7 ≠ 0 := by exact_mod_cast (show 2*m-7 ≠ 0 by linarith)
  have hv := (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₁) h₂) h₃)
  exact ⟨by simpa only [hv,mul_zero,add_zero] using hy,hv⟩

namespace Variation

open Form

variable {j U V : ℂ} {m : ℚ} {w : Sample u v}

theorem flat (h : Variation w j r m false) (hc : Lift.Checks) (hm : m < 1)
    (hk : First v r u.k w.k (w.k*U)) (hq : At v (component u j / S u / r) V) :
    U = 0 ∧ V = 0 := by
  obtain ⟨z,hi⟩ := h.input hk hq
  have hQ := Lift.read h.toTuned (Lift.Q h hi) hc.q_ok
  have hC := Lift.read h.toTuned (Lift.C h hi) hc.c_ok
  have hM := Lift.read h.toTuned (Lift.M h hi) hc.m_ok
  let X := point w j U V m z
  have h₁ : Lift.K.val X = w.k^2 := (pow_two _).symm
  have h₂ : Lift.m.val X = (m:ℂ) := rfl
  have h₃ : Lift.U.val X = U := rfl
  have h₄ : Lift.V.val X = V := rfl
  change Lift.qTest.val X = 0 at hQ
  change Lift.cTest.val X = 0 at hC
  change Lift.mTest.val X = 0 at hM
  simp only [Lift.qTest,Lift.cTest,Lift.mTest,prod,sum,Form.cube,Form.sq,Form.val,
    h₁,h₂,h₃,h₄] at hQ hC hM
  push_cast at hQ hC hM
  obtain ⟨hu,hv⟩ := fractional (Y := w.k^2*U) (V := V) h.positive hm
    (by linear_combination hQ) (by linear_combination hC) (by linear_combination hM)
  exact ⟨(mul_eq_zero.mp hu).resolve_left w.kn,hv⟩

end Variation

end

end QS.ClockCurve.Curve.UnitPlace
