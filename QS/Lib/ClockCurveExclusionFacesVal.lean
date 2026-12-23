module

public import QS.Lib.ClockCurveExclusionFaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Normalize both faces by the same powers of k. -/

public section

namespace QS.ClockCurve.Ray

open ActiveClock Cert RowLift

variable {K : Type*} [Field K] [CharZero K] {k ν x a : K} {y : ℕ → K}

private theorem q_edge_val (hk : k ≠ 0) (hn : ν ≠ 0)
    (h₁ : y 1 = k⁻¹) (h₂ : y 2 = ν) (h₄ : y 4 = x)
    (h₁₂ : y 12 = -(k^2*x^2)/(2*ν)+ν/(2*k^2)) (h₁₉ : y 19 = a) :
    2*ν^2*k^8*qEdge.val y =
      ((k^2*x)^2+ν^2)^3 + 2*(k^2*x)*(2*ν^2*(k^6*a)) := by
  simp only [qEdge, Form.val, Form.sum, Form.prod, Form.sq, h₁, h₂, h₄, h₁₂, h₁₉]
  push_cast
  field_simp
  ring

private theorem m_edge_val (hk : k ≠ 0) (hn : ν ≠ 0)
    (h₀ : y 0 = k) (h₁ : y 1 = k⁻¹) (h₂ : y 2 = ν) (h₃ : y 3 = ν⁻¹) (h₄ : y 4 = x)
    (h₁₂ : y 12 = -(k^2*x^2)/(2*ν)+ν/(2*k^2)) (h₁₉ : y 19 = a) (h₂₁ : y 21 = 0) :
    2*ν^4*k^14*mEdge.val y = 3*(((k^2*x)*((k^2*x)^2+ν^2)^2+2*ν^2*(k^6*a))^2 +
      ν^2*((k^2*x)^2+ν^2)^4) := by
  simp only [mEdge, Form.val, Form.sum, Form.prod, Form.sq, Form.cube, h₀, h₁, h₂, h₃, h₄,
    h₁₂, h₁₉, h₂₁]
  push_cast
  field_simp
  ring

theorem faces_val (s : Bool) (hk : k ≠ 0) (hn : ν ≠ 0)
    (h₀ : y 0 = k) (h₁ : y 1 = k⁻¹) (h₂ : y 2 = ν) (h₃ : y 3 = ν⁻¹)
    (h₄ : y 4 = x) (h₅ : y 5 = x)
    (h₁₂ : y 12 = -(k^2*x^2)/(2*ν)+(if s then 0 else ν)/(2*k^2))
    (h₁₉ : y 19 = a) (h₂₁ : y 21 = 0) :
    let N := if s then 0 else ν
    2*ν^2*k^8*eval y (top s 6 8 jet_Q2_0) =
      ((k^2*x)^2+N^2)^3 + 2*(k^2*x)*(2*ν^2*(k^6*a)) ∧
    2*ν^4*k^14*eval y (top s 10 14 jet_Q3_0) =
      3*(((k^2*x)*((k^2*x)^2+N^2)^2+2*ν^2*(k^6*a))^2 + N^2*((k^2*x)^2+N^2)^4) := by
  cases s with
  | false =>
    rw [(edge_eval qEdge_ok (h₅.trans h₄.symm)).2, (edge_eval mEdge_ok (h₅.trans h₄.symm)).2]
    exact ⟨q_edge_val hk hn h₁ h₂ h₄ h₁₂ h₁₉, m_edge_val hk hn h₀ h₁ h₂ h₃ h₄ h₁₂ h₁₉ h₂₁⟩
  | true =>
    simp only [↓reduceIte, zero_div, add_zero] at h₁₂
    rw [steep_q, steep_m, (Form.check_sound Form.check_second y).2.1,
      (Form.check_sound Form.check_third y).2.1,
      Form.second_val hk hn h₁ h₂ h₄ h₅ h₁₂ h₁₉, Form.third_val hk hn h₀ h₁ h₂ h₃ h₄ h₅ h₁₂ h₁₉ h₂₁]
    norm_num
    constructor <;> field_simp

end QS.ClockCurve.Ray
