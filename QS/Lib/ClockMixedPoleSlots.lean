module

public import QS.Lib.ClockMixedPoleParameters
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Match every variable of the original packed inputs. In particular
the opposite phases re-enter the lift at relative orders two and four. -/

public section

namespace QS.ClockCurve.Curve.Mixed.Approx

open ActiveClock TaylorField LaurentSeries Slice PressureRowModel
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} {m : ℕ} {j : JetData} (a : Approx w m j)
  (r L t h : ℂ)
include a

theorem oscillator {l i : ℕ} (hl : l ≤ 4) (hi : TransportPairs.slot l i) :
    Fits w m (u.cosMode l i/u.k^i) (j.cos (params u r L t h) l i) ∧
    Fits w m (u.sinMode l i/u.k^i) (j.sin (params u r L t h) l i) := by
  have hp := (Fits.num w m (u.amp l i)).mul (a.Z.pow i)
  have hn := (Fits.num w m (conj (u.amp l i))).mul
    (((Fits.phase w m).mul a.inv).pow i)
  have he := u.plus hl hi
  have hf := u.minus hl hi
  rw [map_mul,map_ofNat] at he hf
  have hc : u.cosMode l i/u.k^i =
      c (u.amp l i)*(u.z/u.k)^i + c (conj (u.amp l i))*(q u*u.k⁻¹)^i := by
    apply mul_right_cancel₀ (pow_ne_zero i u.nk)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ u.nk),div_pow,← div_eq_mul_inv,div_pow,
      add_mul,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ u.nk),mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ u.nk),q]
    apply mul_left_cancel₀ two_ne
    linear_combination he+hf
  have hs : u.sinMode l i/u.k^i =
      c (-Complex.I)*(c (u.amp l i)*(u.z/u.k)^i - c (conj (u.amp l i))*(q u*u.k⁻¹)^i) := by
    apply mul_right_cancel₀ (pow_ne_zero i u.nk)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ u.nk),div_pow,← div_eq_mul_inv,div_pow,
      mul_assoc,sub_mul,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ u.nk),mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ u.nk),q,map_neg]
    apply mul_left_cancel₀ two_ne
    linear_combination -c Complex.I*(he-hf) + 2*u.sinMode l i*ci_sq
  rw [hc,hs]
  exact ⟨hp.add hn,(Fits.num w m (-Complex.I)).mul (hp.sub hn)⟩

theorem p_iter (i : ℕ) :
    Fits w m ((derivative ℂ)^[i] u.p) ((params u r L t h).D^[i] j.p) := by
  induction i with
  | zero => exact a.p
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.D (Expansion.mem_iter u.state.2.2.2.2.1 i)

theorem y_iter (i : ℕ) :
    Fits w m ((derivative ℂ)^[i] u.Y/u.k) ((j.dy (params u r L t h))^[i] j.y) := by
  induction i with
  | zero => exact a.y
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    convert (ih.D (div_mem (Expansion.mem_iter u.state.2.2.2.2.2 i) u.state.1)).add (a.P.mul ih) using 1
    rw [div_eq_mul_inv,div_eq_mul_inv,derivative_mul,derivative_inv u.nk,Curve.P]
    have hn := u.nk
    field_simp
    ring
    rfl

theorem slots (i : ℕ) (hi : i < 39) :
    Fits w m (scale u (weight i) (jetVars u.d u.s i)) (j.slots (params u r L t h) i) := by
  by_cases ha : i ≤ 4
  · interval_cases i
    · change Fits w m (u.k*u.k^(-(1:ℤ))) 1
      rw [zpow_neg,zpow_one,mul_inv_cancel₀ u.nk]
      exact Fits.one w m
    · rw [jet_k_inv u.hr u.hs]
      change Fits w m (u.k⁻¹*u.k^(-(-1:ℤ))) 1
      rw [neg_neg,zpow_one,inv_mul_cancel₀ u.nk]
      exact Fits.one w m
    · rw [jet_n]
      rw [show weight 2 = 0 from rfl,scale,neg_zero,zpow_zero,mul_one]
      exact Fits.num w m u.n
    · have he : jetVars u.d u.s 3 = c u.n⁻¹ := by
        change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [he,show weight 3 = 0 from rfl,scale,neg_zero,zpow_zero,mul_one]
      exact Fits.num w m u.n⁻¹
    · rw [show weight 4 = 0 from rfl,scale,neg_zero,zpow_zero,mul_one]
      exact a.x
  by_cases hb : i < 12
  · have he := jet_p u.d u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at he
    rw [show weight i = 0 by unfold weight; split_ifs <;> omega,scale,neg_zero,zpow_zero,
      mul_one,he,← Tilt.taylor_iter]
    rw [JetData.slots,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left hb]
    exact a.p_iter r L t h _
  by_cases hc : i < 19
  · have he := jet_Y u.d u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at he
    rw [show weight i = 1 by unfold weight; split_ifs <;> omega,scale,zpow_neg,zpow_one,
      ← div_eq_mul_inv,he,← Tilt.taylor_iter]
    rw [JetData.slots,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right hb,ite_eq_left hc]
    exact a.y_iter r L t h _
  by_cases hd : 25 ≤ i
  · have he : jetVars u.d u.s i = c (params u r L t h |>.profile i) := by
      interval_cases i <;> exact taylor_const _ _
    rw [he,show weight i = 0 by unfold weight; split_ifs <;> omega,scale,neg_zero,zpow_zero,mul_one]
    rw [show j.slots (params u r L t h) i = Polynomial.C ((params u r L t h).profile i) by
      unfold JetData.slots; split_ifs <;> first | rfl | omega]
    exact Fits.num w m _
  have h₁ := a.oscillator r L t h (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  have h₂ := a.oscillator r L t h (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
  have h₃ := a.oscillator r L t h (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 1)
  have h₄ := a.oscillator r L t h (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3)
  have hl : 19 ≤ i := by omega
  have hr : i ≤ 24 := by omega
  have hs (d : ℕ) (x : Ser) : scale u d x = x/u.k^d := by
    rw [scale,zpow_neg,zpow_natCast,div_eq_mul_inv]
  interval_cases i
  · rw [show weight 19 = (1:ℕ) from rfl,hs]; exact h₁.1
  · rw [show weight 20 = (1:ℕ) from rfl,hs]; exact h₁.2
  · rw [show weight 21 = (2:ℕ) from rfl,hs]; exact h₂.1
  · rw [show weight 22 = (2:ℕ) from rfl,hs]; exact h₂.2
  · rw [show weight 23 = (1:ℕ) from rfl,hs]; exact h₃.1
  · rw [show weight 24 = (3:ℕ) from rfl,hs]; exact h₄.1

end QS.ClockCurve.Curve.Mixed.Approx

end
