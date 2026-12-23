module

public import QS.Lib.ClockPhaseSlowRead
public import QS.Lib.ClockPhaseSlowChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The KQ limit kills the common factor H. The C32 combination
then forces Z to vanish. Since B = 0, the first limit also gives I₂ = 0. -/

@[expose] public section

namespace QS.ClockCurve.PhaseSlow

open Pressure ActiveClock Packed Cert RowLift LaurentSeries TaylorField MomentField
open Curve Curve.PhaseTest Curve.Ramification

noncomputable section

variable {u : Curve} {j : ℂ} {a : Ser} {p : Packed}

variable {w : Place} {r L : ℂ}

theorem factor_reg (h : PhaseTest.Frame u r L) (hp : Bad u w) (hj : Signed u w j) :
    (u.shift j)⁻¹^2 * factor u j ∈ w.reg := by
  obtain ⟨b,ha⟩ := h.point hp
  have hh := shift_pole hp (h.ordinary hp.1).1 hj.sq
  have ht := inv_mem (h.shift j)
  have he := scale_P h ha ht (scale_small hh) (inverse_rate h hp hj)
  have h₀ : (u.shift j)⁻¹*u.P ∈ w.reg := by simpa using he 0
  have h₁ : (u.shift j)⁻¹^2 * derivative ℂ u.P ∈ w.reg := by
    simpa using he 1
  have h₂ := w.reg.add_mem (w.reg.pow_mem h₀ 2) h₁
  convert w.reg.add_mem (w.reg.add_mem (ofNat_mem _ 12)
    (w.reg.mul_mem (w.reg.neg_mem (ofNat_mem _ 72)) h₀))
    (w.reg.mul_mem (w.reg.neg_mem (ofNat_mem _ 32)) h₂) using 1
  unfold factor
  field_simp [scale_ne hh]

theorem slow_test (h : PhaseTest.Frame u r L) (hp : Bad u w) (hj : Signed u w j)
    (hz : w.small u.K) (hd : w.small (derivative ℂ u.K)) :
    w.small (q u j/u.K) ∧ (u.d.profiles.I₂:ℂ) = 0 := by
  have hh := shift_pole hp hz.regular hj.sq
  have hn := scale_ne hh
  have hl := chart h hp hj hz hd
  obtain ⟨hq,hr⟩ := remainders u hj.sq
  have hq' := bounded (inv_ne_zero hn) (scale_small hh) hl hq Q_ok
  have hr' := bounded (inv_ne_zero hn) (scale_small hh) hl hr R_ok
  have hH : w.small (onset u j) := by
    have hm : w.small (c (-256*u.n) * onset u j) := by
      convert hq' using 1
      rw [zpow_one,map_mul,map_neg,map_ofNat]
      field_simp
    exact hm.factor.resolve_left (fun e => mul_ne_zero (by norm_num) u.nn e.const_zero)
  have hZ : w.small (q u j/u.K) := by
    have he := hH.mul (factor_reg h hp hj)
    have hm : w.small (c (43008*u.n)*(q u j/u.K)) := by
      convert hr'.add (he.mul (ofNat_mem _ 64)) using 1
      rw [map_mul,map_ofNat,show ((u.shift j)⁻¹)^(3:ℤ) = ((u.shift j)⁻¹)^3 by rfl]
      field_simp
      ring
    exact hm.factor.resolve_left (fun e => mul_ne_zero (by norm_num) u.nn e.const_zero)
  have hb := u.real_g.mp h.real
  have he := hH.add (hZ.mul (w.reg.mul_mem (ofNat_mem _ 2) (w.const u.n)))
  rw [onset,mul_comm (q u j/u.K),sub_add_cancel,hb,mul_zero,zero_add] at he
  have hn' : j ≠ 0 := by intro e; have hh' := hj.sq; simp [e] at hh'
  exact ⟨hZ,sq_eq_zero_iff.mp ((mul_eq_zero.mp he.const_zero).resolve_left hn')⟩

end
end QS.ClockCurve.PhaseSlow
