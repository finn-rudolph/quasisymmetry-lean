module

public import QS.Lib.ClockEndBalanceSlowPoint
public import QS.Lib.ClockEndBalanceMiddleSingular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! At speed 2/3 with no matching second harmonic, the apparent
degree-three terms of M are smaller than k². This remains true with
the first harmonic present at a lower order. -/

public section

namespace QS.ClockCurve.Curve.Rates.SlowCase.Limit

open ActiveClock LaurentSeries MomentField Middle

variable {u : Curve} {w : EndPlace u} {t : ℂ} (h : Limit w t)
include h

theorem coefficient_mem : coefficient u u.k ∈ w.reg := by
  have he : AtValue w (u.Y/u.k^1) t := by rw [pow_one]; exact h.spin
  have hy (j : ℕ) : (derivative ℂ)^[j] u.Y/u.k ∈ w.reg := by
    have hh := (he.scaled_iter 1 j u.state.2.2.2.2.2).regular
    rwa [pow_one] at hh
  have hp := h.signed.hp.regular
  have hx := h.signed.hx.regular
  have h₀ := h.spin.regular
  have h₁ : derivative ℂ u.Y/u.k ∈ w.reg := hy 1
  unfold coefficient
  exact w.reg.add_mem (w.reg.sub_mem (w.reg.sub_mem (w.reg.sub_mem
    (w.reg.mul_mem (w.reg.pow_mem (w.const _) 2) h₀)
    (w.reg.mul_mem (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 2) hx) hp) h₀))
    (w.reg.mul_mem hx h₁)) (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 4) hp) h₁))
    (w.reg.mul_mem (ofNat_mem _ 2) (hy 2))

theorem phase_small :
    w.small ((u.sinMode 1 1-u.x*u.cosMode 1 1/c u.n)/u.k) := by
  have hx : AtValue w u.x (-Complex.I*u.n) := by
    simpa only [EndPlace.rate,Rat.cast_neg,Rat.cast_one,mul_neg,mul_one,neg_mul] using h.signed.hx
  have hc := w.correction_bound h.signed.hk hx u.nk u.state.1 h.signed.hk.le h.spin.regular
    (by rw [h.index]; norm_num)
  have ha : w.small (u.cosMode 1 1/u.K) := by
    simpa only [AtValue,mul_zero,map_zero,sub_zero] using h.pair.ha
  have ht := (w.small_inv h.signed.hk).mul (w.return_mode (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1))
  convert ht.sub (ha.mul (w.reg.mul_mem hc (w.const u.n⁻¹))) using 1
  rw [tiltCorrection,map_mul,map_inv₀]
  have hk := u.nk
  have hK := u.nK
  have hn := u.cn
  field_simp
  ring

theorem remainder : w.small (Slice.scale u 2 (Cert.eval (jetVars u.d u.s) Middle.tail)) := by
  have he := singular_exact h.absent u.nk
  rw [tail_exact,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,Cap.scaled_nat]
  have ht := h.phase_small.mul (w.reg.mul_mem (w.reg.neg_mem (ofNat_mem _ 6)) h.coefficient_mem)
  convert ht using 1
  rw [div_eq_iff u.nk] at he
  rw [he]
  have hk := u.nk
  field_simp

theorem slow_signature : u.Signature (3/2) (7/2) := h.signature h.remainder

end QS.ClockCurve.Curve.Rates.SlowCase.Limit
