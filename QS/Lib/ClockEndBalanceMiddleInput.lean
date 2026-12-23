module

public import QS.Lib.ClockEndBalanceMiddleCode
public import QS.Lib.ClockEndBalanceMiddleBand
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! Identify each scaled jet with its prescribed leading coefficient. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Middle

open ActiveClock PressureRowModel Slice.Lift TaylorField LaurentSeries Cap.Boundary

noncomputable section

variable {u : Curve} {w : EndPlace u} {s : ℚ}

def input (w : EndPlace u) (s : ℚ) (a b : ℂ) : Args :=
  ⟨u,w.index u.k,s,w.index u.Y,a,b⟩

structure Fits (w : EndPlace u) (s : ℚ) (a b : ℂ) : Prop where
  h₁ : AtValue w (u.cosMode 1 1/u.Y^2) (Complex.I*(u.n^1*a))
  h₂ : AtValue w (u.sinMode 1 1/u.Y^2) (u.n^1*a)
  h₃ : AtValue w (u.cosMode 2 2/u.Y^3) (Complex.I*(u.n^2*b))
  h₄ : AtValue w (u.sinMode 2 2/u.Y^3) (u.n^2*b)
  ma : a ≠ 0 → 2*w.index u.Y = 1
  mb : b ≠ 0 → 3*w.index u.Y = 2

namespace Band

variable (h : Band w s)
include h

theorem fits : ∃ a b, Fits w s a b := by
  obtain ⟨ha,hb⟩ := h.modes
  obtain ⟨a,h₁,h₂,h₅⟩ := h.norm_mode (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) (by decide : 0 < 2)
    (by simpa only [Nat.cast_ofNat] using ha) 1
  obtain ⟨b,h₃,h₄,h₆⟩ := h.norm_mode (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) (by decide : 0 < 3)
    (by simpa only [Nat.cast_ofNat] using hb) 2
  exact ⟨a,b,h₁,h₂,h₃,h₄,by simpa only [Nat.cast_ofNat,Nat.cast_one] using h₅,
    by simpa only [Nat.cast_ofNat] using h₆⟩

theorem iter (j : ℕ) : AtValue w ((derivative ℂ)^[j] u.Y/u.Y) (EndPlace.rate u (w.index u.Y)^j) := by
  have he : AtValue w (u.Y/u.Y) 1 := by
    rw [div_self h.ny]
    simpa only [map_one] using AtValue.fixed w 1
  simpa only [mul_one] using he.ratio_iter u.state.2.2.2.2.2 u.state.2.2.2.2.2 h.ny j

theorem p_slot (a b : ℂ) {i : ℕ} (hi : 5 ≤ i) (hj : i < 12) :
    AtValue w (jetVars u.d u.s i) ((src i).val (input w s a b).env) := by
  have he := jet_p u.d u.s (i-5) (by omega)
  rw [show 5+(i-5) = i by omega] at he
  rw [he,← Tilt.taylor_iter]
  have hh := h.hp.constant_iter (i-5) u.state.2.2.2.2.1
  by_cases hi' : i = 5
  · subst i
    rw [ite_eq_left (by decide)] at hh
    change AtValue w _ (Complex.I*u.n*((w.index u.k:ℂ)+((-1:ℤ):ℂ)*s))
    rw [show Complex.I*u.n*((w.index u.k:ℂ)+((-1:ℤ):ℂ)*s) = EndPlace.rate u (w.index u.k-s) by
      unfold EndPlace.rate
      push_cast
      ring]
    exact hh
  rw [ite_eq_right (by omega)] at hh
  have hs : src i = nilSlot := by
    rw [src,ite_eq_left hj]
    unfold Cap.Boundary.src
    split_ifs <;> first | rfl | omega
  rw [hs,nilSlot,Form.val,Form.val,Form.val,Int.cast_one,Int.cast_neg,Int.cast_one,add_neg_cancel]
  exact hh

theorem slots {a b : ℂ} (f : Fits w s a b) :
    Cone.Slots h.scales weights (input w s a b).env src (masked u.d u.s) := by
  intro i hi
  unfold Cone.vars masked
  split
  · rename_i he
    rw [Cone.norm,zero_mul,zero_mul,show src i = nilSlot by rcases he with rfl|rfl <;> rfl]
    simpa only [nilSlot,Form.val,Int.cast_neg,Int.cast_one,add_neg_cancel,map_zero] using AtValue.fixed w 0
  rename_i hne
  by_cases h₀ : i ≤ 1
  · have ht : Cone.norm h.scales (weights.g i) (weights.h i) (jetVars u.d u.s i) = 1 := by
      interval_cases i
      · rw [show weights.g 0 = 1 from rfl,show weights.h 0 = 1 from rfl,h.norm_k]
        exact div_self u.nk
      · rw [jet_k_inv u.hr u.hs]
        change (u.k)⁻¹*(u.k/u.Y)^(-1:ℤ)*(u.Y/u.K)^(-1:ℤ) = _
        have hk := u.nk
        have hy := h.ny
        rw [zpow_neg_one,zpow_neg_one,K]
        field_simp
    rw [ht,show src i = .num 1 by interval_cases i <;> rfl,Form.val,Int.cast_one]
    simpa only [map_one] using AtValue.fixed w 1
  by_cases h₁ : i < 12 ∨ 25 ≤ i
  · have hw (l : Envelope.Level) : l.wt i = 0 := by unfold Envelope.Level.wt; split_ifs <;> omega
    rw [Cone.norm,show weights.g i = 0 from hw _,show weights.h i = 0 from hw _,
      zpow_zero,mul_one,zpow_zero,mul_one]
    by_cases h₂ : 25 ≤ i
    · have hh : jetVars u.d u.s i = c ((input w s a b).env i) := by
        interval_cases i <;> exact taylor_const _ _
      have hs : src i = .v i := by unfold src; split_ifs <;> first | rfl | omega
      rw [hh,hs]
      exact AtValue.fixed w _
    by_cases h₃ : 5 ≤ i
    · exact h.p_slot a b h₃ (by omega)
    rcases (show i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl
    · rw [jet_n]
      exact AtValue.fixed w _
    · have he : jetVars u.d u.s 3 = c (u.n⁻¹) := by
        change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [he]
      exact AtValue.fixed w _
    · change AtValue w u.x (((-1:ℤ):ℂ)*(Complex.I*u.n*s))
      simpa only [EndPlace.rate,Rat.cast_neg,mul_neg,Int.cast_neg,Int.cast_one,neg_one_mul] using h.hx
  by_cases h₂ : i < 19
  · have hw (l : Envelope.Level) : l.wt i = l.y := by
      unfold Envelope.Level.wt; split_ifs <;> first | rfl | omega
    have he := jet_Y u.d u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at he
    rw [show weights.g i = 2*((1:ℕ):ℤ) from hw _,show weights.h i = ((1:ℕ):ℤ) from hw _,
      h.norm_y,pow_one,he,← Tilt.taylor_iter,src,ite_eq_right (by omega),ite_eq_left h₂,Cap.raised_val]
    exact h.iter _
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 by omega) with
    rfl|rfl|rfl|rfl
  · rw [show weights.g 19 = 2*((2:ℕ):ℤ) from rfl,show weights.h 19 = ((2:ℕ):ℤ) from rfl,
      h.norm_y,show src 19 = .times Slice.Lift.J (arc 1 Cap.Boundary.A) from rfl,Form.val,arc,Form.val,Cap.raised_val]
    exact f.h₁
  · rw [show weights.g 20 = 2*((2:ℕ):ℤ) from rfl,show weights.h 20 = ((2:ℕ):ℤ) from rfl,
      h.norm_y,show src 20 = arc 1 Cap.Boundary.A from rfl,arc,Form.val,Cap.raised_val]
    exact f.h₂
  · rw [show weights.g 21 = 2*((3:ℕ):ℤ) from rfl,show weights.h 21 = ((3:ℕ):ℤ) from rfl,
      h.norm_y,show src 21 = .times Slice.Lift.J (arc 2 Cap.Boundary.B) from rfl,Form.val,arc,Form.val,Cap.raised_val]
    exact f.h₃
  · rw [show weights.g 22 = 2*((3:ℕ):ℤ) from rfl,show weights.h 22 = ((3:ℕ):ℤ) from rfl,
      h.norm_y,show src 22 = arc 2 Cap.Boundary.B from rfl,arc,Form.val,Cap.raised_val]
    exact f.h₄

end Band

end

end QS.ClockCurve.Curve.Middle
