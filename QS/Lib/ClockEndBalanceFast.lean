module

public import QS.Lib.ClockEndBalanceSlowEnd
public import QS.Lib.ClockEndBalanceStationaryEnd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Leading balances with spin asymptotic to a nonzero multiple of k.
The tilt correction equation also rules out positive speed 2. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates

open ActiveClock LaurentSeries

noncomputable section

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b : ℂ}

structure Fast (w : EndPlace u) (s : ℚ) (t a b : ℂ) : Prop where
  sign : Signed w s
  spin : AtValue w (u.Y/u.k) t
  nt : t ≠ 0
  pair : Pair w u.k a b
  eqs : Balance (w.index u.k) s (w.index u.k) t (t^2) a b

namespace Fast

variable (h : Fast w s t a b)
include h

theorem pos : 0 < w.index u.k := w.positive h.sign.hk

theorem orientation (hr : w.index u.k*s > 0) : s = 1 := by
  rcases h.sign.sign with e|e
  · exact e
  rw [e] at hr
  linarith [h.pos]

theorem mismatch (he : w.index u.k*s ≠ 1) (ha : a = 0) (hb : b = 0) :
    9*(w.index u.k:ℂ)*s + 2*t^2 - 4 = 0 :=
  (h.eqs.fast_unmatched ha hb rfl).resolve_left he

theorem tilt_residue (hs : s = 1) (hr : w.index u.k ≤ 2) :
    ∃ z : ℂ, AtValue w (u.tiltCorrection u.k) z ∧
      Complex.I*(w.index u.k-2)*z+2*t = 0 := by
  subst s
  have hc := w.correction_bound h.sign.hk h.sign.growing u.nk u.state.1 h.sign.hk.le
    h.spin.regular (by linarith)
  obtain ⟨z,hz⟩ := w.regular_value (EndPlace.correction_mem u.state.1) hc
  have hd := w.drift_val h.sign.growing u.nk u.state.1
  have hh := (hz.D (EndPlace.correction_mem u.state.1)).sub (hd.mul hz)
  rw [correction_D u u.nk] at hh
  have hk : AtValue w (u.K⁻¹*u.k⁻¹) 0 := by
    rw [AtValue,map_zero,sub_zero]
    exact (w.inv_K h.sign.hk).mul (w.inv_mem h.sign.hk.le)
  have hm := ((AtValue.fixed w (2*u.n)).mul h.spin).sub (((AtValue.fixed w u.n).pow 2).mul hk)
  rw [map_mul,map_ofNat,mul_zero,sub_zero] at hm
  have he := hm.unique hh
  simp only [EndPlace.rate,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] at he
  refine ⟨z,hz,?_⟩
  apply mul_left_cancel₀ u.nn
  linear_combination he

theorem nonresonance : w.index u.k*s ≠ 2 := by
  intro e
  have hs := h.orientation (by linarith)
  rw [hs,mul_one] at e
  obtain ⟨_,_,hz⟩ := h.tilt_residue hs e.le
  rw [e,Rat.cast_ofNat,sub_self,mul_zero,zero_mul,zero_add] at hz
  exact h.nt ((mul_eq_zero.mp hz).resolve_left two_ne_zero)

theorem leading_profile (hs : s = 1) (ha : a = 0) :
    u.Δ+Complex.I*u.B = 1/2-w.index u.k-(4*w.index u.k-1)*t^2 := by
  subst s a
  let z := rapid w 1 t 0 b
  have hv : z.profile u₁ := (Point.fast_rows (fast_point h.sign h.spin h.pair) rfl).1
  have h₀ : z.env 27-z.env 25 = u.Δ := rfl
  have h₁ : z.env 26 = u.B := rfl
  rw [← h₀]
  simp only [Point.profile,u₁,u₀,Form.sum,Form.sq,Form.prod,Form.val,Slice.Lift.neg,
    z.j_val,z.s_val,z.r_val,z.a_val,z.t_val,h₁] at hv
  rw [show z.r = w.index u.k from rfl,show z.s = 1 from rfl,show z.a = 0 from rfl,
    show z.t = t from rfl] at hv
  push_cast at hv
  linear_combination -hv/6

theorem slow (hs : s = 1) (hr : w.index u.k = 2/3) (ht : t^2 = -1) :
    SlowCase.Limit w t := by
  subst s
  have ha : a = 0 := by by_contra hn; linarith [h.pair.ma hn]
  have hb : b = 0 := by
    by_contra hn
    have hp := (h.eqs.fast_matched hn rfl rfl).2.2
    rw [ht,neg_add_cancel,mul_zero] at hp
    exact hn ((mul_eq_zero.mp hp).resolve_left (by norm_num))
  subst a b
  exact ⟨h.sign,hr,h.spin,ht,h.pair⟩

end Fast

end

end QS.ClockCurve.Curve.Rates
