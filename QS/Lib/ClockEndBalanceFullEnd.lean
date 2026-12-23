module

public import QS.Lib.ClockEndBalanceFullLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The first oscillator is absent at unit speed with bounded spin.
With it gone, the first possible nonintegral term in N is just the
index-three cosine. -/

public section

namespace QS.ClockCurve.Curve.Full.Pole

open ActiveClock MomentField IntermediateField LaurentSeries

variable {u : Curve} {w : EndPlace u} (h : Pole w)
include h

theorem linear_zero : w.small (u.p/u.k⁻¹) ∧ w.small (X u 19/u.k⁻¹) := by
  have he := inv_ne_zero u.nk
  have hf := inv_mem u.state.1
  have hl : 0 < w.o u.k⁻¹ := by rw [w.law.inv u.nk]; exact neg_pos.mpr h.sign.hk
  have hi := (w.law.inv u.nk).le
  have hc (x : Ser) (hx : OrdGe w.o x (-w.o u.k)) : x/u.k⁻¹ ∈ w.reg := by
    exact (w.law.ge_div hx he).mono (by linarith)
  obtain ⟨r,hp⟩ := w.regular_value (div_mem u.state.2.2.2.2.1 hf) (hc _ h.p_bound)
  have hX : X u 19 ∈ u.E := by
    rw [Full.first u (by decide) rfl]
    exact div_mem (u.modes (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)).1 (pow_mem u.state.1 2)
  obtain ⟨a,ha⟩ := w.regular_value (div_mem hX hf) (hc _ h.first)
  have hq := h.q_read he hf hl hi hp ha
  rw [EndPlace.index,w.law.inv u.nk,neg_div,← EndPlace.index,h.hr,Rat.cast_neg,Rat.cast_one] at hq
  have hx : a = 2*r := by linear_combination -hq
  have hz := h.m_read he hl hi hp ha hx
  rw [hz,mul_zero] at hx
  rw [AtValue,hz,map_zero,sub_zero] at hp
  rw [AtValue,hx,map_zero,sub_zero] at ha
  exact ⟨hp,ha⟩

theorem first_missing : ¬u.present 1 1 := by
  have ha := h.linear_zero.2
  rw [Full.first u (by decide) rfl] at ha
  change w.small (u.cosMode 1 1/u.K/u.k⁻¹) at ha
  have hn := u.nk
  rw [K,show u.cosMode 1 1/u.k^2/u.k⁻¹ = u.cosMode 1 1/u.k^1 by field_simp] at ha
  exact w.absent_at (by decide : 1 ≤ 4) (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
    (d := 1) (by rw [AtValue,map_zero,sub_zero]; exact ha) (by rw [h.hr]; norm_num)

theorem precision : ∃ t : ℚ, 0 ≤ t ∧ t ≤ -w.o u.k ∧ -w.o u.k < 2*t ∧
    OrdGe w.o u.p (2*t) := by
  by_cases he : u.p = 0
  · exact ⟨-w.o u.k,neg_nonneg.mpr h.sign.hk.le,le_rfl,by linarith [h.sign.hk],Or.inl he⟩
  have hv := h.linear_zero.1.resolve_left (div_ne_zero he (inv_ne_zero u.nk))
  rw [w.law.div he (inv_ne_zero u.nk),w.law.inv u.nk] at hv
  have hk := h.sign.hk
  by_cases hb : w.o u.p ≤ -2*w.o u.k
  · exact ⟨w.o u.p/2,by linarith,by linarith,by linarith,Or.inr (by linarith)⟩
  exact ⟨-w.o u.k,by linarith,le_rfl,by linarith,Or.inr (by linarith)⟩

theorem third_missing (hn : testN = true) : ¬u.present 3 3 := by
  obtain ⟨t,ht,hk,hl,hp⟩ := h.precision
  have ha : X u 19 = 0 := by
    rw [Full.first u (by decide) rfl]
    change u.cosMode 1 1/u.K = 0
    rw [cosMode,(inactive_zero u.hr u.hs (by decide)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h.first_missing).1,zero_div]
  have hh := h.slots true hk hp (Or.inl ha)
  have hv := h.inputs.checked ht hk hh (rules_ok u h.sig) hn u.four_rows.2
  change OrdGe w.o (((216:ℤ):Ser) * X u 24) _ at hv
  rw [← map_intCast c] at hv
  have hc : c ((216:ℤ):ℂ) ≠ 0 := (map_ne_zero c).mpr (by norm_num)
  have hu := w.cancel hc (w.ord_c hc) hv
  rw [Full.third u (by decide) rfl] at hu
  intro hx
  obtain ⟨he,ho⟩ := (w.phase_exact (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3) hx).1
  have hj := hu.resolve_left (div_ne_zero he (pow_ne_zero _ u.nk))
  change 2*t ≤ w.o (u.cosMode 3 3/u.k^4) at hj
  rw [w.law.div he (pow_ne_zero _ u.nk),ho,w.law.pow u.nk,Nat.cast_ofNat,Nat.cast_ofNat] at hj
  linarith [h.speed]

end QS.ClockCurve.Curve.Full.Pole
