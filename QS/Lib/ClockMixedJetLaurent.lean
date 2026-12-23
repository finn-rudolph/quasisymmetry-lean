module

public import QS.Lib.ClockMixedJetResponse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! At the resonance m = 3 replace Q by the reflected H equation.
The reciprocal U has change opposite to z since both start with 1. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

variable {e : Input} {r t : State} {m : ℕ}

theorem State.U_first (hz : r.z.coeff 0 = 1) : r.U.coeff 0 = 1 := by
  have he := (State.unit hz).at_lt (by decide : 0 < 7)
  rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
    ← Polynomial.coeff_zero_eq_eval_zero,← Polynomial.coeff_zero_eq_eval_zero,hz,mul_one] at he
  simpa using he

namespace Moving

variable (h : Moving e m r t)
include h

theorem U_change (hm : m < 7) : Change m r.U t.U 1 (-diff m r.z t.z) := by
  have hz := h.st.z.1
  have ht := (h.z.at_lt h.pos).symm.trans hz
  have hu := State.U_first hz
  refine ⟨h.pos,h.toMatch.U,hu,?_⟩
  have he := h.toMatch.U.product h.z h.pos
  rw [(State.unit hz).at_lt hm,(State.unit ht).at_lt hm,hu,hz] at he
  unfold diff
  linear_combination -he

theorem body_change :
    Change m (r.body e) (t.body e) (e.g^2-e.a*e.g) (2*e.g^2*diff m r.y t.y) := by
  have hx : Change m r.x t.x 1 0 := by
    simpa only [h.st.x.1] using h.x.fixed h.pos h.fixed
  have hh : Change m r.h t.h 0 0 := by
    simpa [State.h] using h.toMatch.invK.fixed h.pos (h.toMatch.later.at_lt (Nat.lt_succ_self m))
  have h4 : Change m (r.h^4) (t.h^4) 0 0 := by
    simpa only [show (4:ℕ) = 2*2 by decide,pow_mul,zero_pow (by decide : 2 ≠ 0),
      mul_zero] using hh.square.square
  have h1 : Change m 1 1 1 0 := by simpa using Change.number h.pos 1
  have hl := (Change.number h.pos e.g).mul
    (((((Change.number h.pos (e.F*e.g⁻¹)).neg.mul (h.changeP.mul hh).square).add
      ((Change.number h.pos e.g).mul h.y₀.square)).sub (Change.number h.pos e.a)).sub
        ((Change.number h.pos (e.b/2)).mul ((h1.sub hx.square).add
          ((Change.number h.pos (e.F*(e.g⁻¹)^2)).mul h4))))
  unfold State.body
  convert hl using 1 <;> ring

theorem H_change (hm : m < 7) :
    diff m (r.H e) (t.H e) =
      -2*(e.g^2-e.a*e.g)*diff m r.z t.z + 2*e.g^2*diff m r.y t.y := by
  refine ((h.U_change hm).square.mul h.body_change).diff.trans ?_
  ring

end Moving

end
end QS.ClockCurve.Curve.Mixed.Jet
