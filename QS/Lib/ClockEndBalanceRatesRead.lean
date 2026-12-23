module

public import QS.Lib.ClockEndBalanceRatesEval
public import QS.Lib.ClockEndBalanceRatesAlgebra
public import QS.Lib.ClockEndBalanceRatesM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Read the identities in the scalar normalization of the rate test. -/

public section

namespace QS.ClockCurve.Curve.Rates.Point

open ActiveClock Cap.Boundary Slice.Lift

variable (z : Point)

theorem u₀_read : z.profile u₀ ↔
    6*z.u.Δ+6*z.r*z.s+6*Complex.I*z.s*z.u.B-3+2*z.a*(z.r-z.s-1) = 0 := by
  have h₁ : z.env 26 = z.u.B := rfl
  have h₂ : z.env 27 - z.env 25 = z.u.Δ := rfl
  rw [← h₂]
  simp only [profile,u₀,Form.sum,Form.prod,neg,Form.val,z.j_val,z.r_val,z.s_val,z.a_val,h₁]
  push_cast
  constructor <;> intro h <;> linear_combination -h

theorem c₁_read : c₁.val z.env = column z.r z.s z.r z.t (z.t^2) z.a z.b := by
  simp only [c₁,Form.prod,Form.sum,neg,Form.cube,Form.sq,Form.val,z.r_val,z.s_val,z.a_val,
    z.b_val,z.t_val,column]
  push_cast
  ring

theorem c₀_read : c₀.val z.env = column z.r z.s z.p 1 0 z.a z.b := by
  simp only [c₀,Form.prod,Form.sum,neg,Form.sq,Form.val,z.r_val,z.s_val,z.a_val,
    z.b_val,z.p_val,column]
  push_cast
  ring

theorem m_read (p t : Form) :
    (m₀ p t).val z.env = pilot z.r z.s (p.val z.env) (t.val z.env) z.a z.b := by
  simp only [m₀,Form.prod,Form.sum,neg,Form.sq,Form.val,z.r_val,z.s_val,z.a_val,z.b_val,pilot]
  push_cast
  ring

variable {z} {w : EndPlace z.u} (h : z.Fits w)
include h

theorem fast_balance (hd : z.d = .fast) (ht : z.t ≠ 0)
    (ha : z.a ≠ 0 → 2*z.r = 1) (hb : z.b ≠ 0 → 2*z.r+z.r = 2) :
    Balance z.r z.s z.r z.t (z.t^2) z.a z.b := by
  have hs := fast h hd
  rw [hd] at hs
  have hc := (fast_rows h hd).2
  have hm := z.of_m (hs.checked h.signed.hk M₁ (valid h) z.m_zero)
  rw [z.m_read,z.t_val,z.r_val] at hm
  rw [z.c₁_read] at hc
  exact ⟨h.rate ▸ w.positive h.signed.hk,le_rfl,h.signed.sign,ht,ha,hb,hc,hm⟩

theorem inner_balance (e : Between (z := z) w) (hp : 0 < z.p) (hr : z.p < z.r)
    (ha : z.a ≠ 0 → 2*z.r = 1) (hb : z.b ≠ 0 → 2*z.r+z.p = 2) :
    Balance z.r z.s z.p 1 0 z.a z.b := by
  have hs := Between.inner h e
  rw [e.chart] at hs
  have hc := (inner_rows h e).2
  have hm := z.of_m (hs.checked M₂ (valid h) z.m_zero)
  rw [z.m_read,z.p_val,Form.val,Int.cast_one] at hm
  rw [z.c₀_read] at hc
  exact ⟨hp,hr.le,h.signed.sign,one_ne_zero,ha,hb,hc,hm⟩

end QS.ClockCurve.Curve.Rates.Point
