module

public import QS.Lib.ClockCurveExclusionUnit
public import QS.Lib.ClockCurveExclusionWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Bounds on all input jets at a logarithmic zero before the shift. -/

@[expose] public section

namespace QS.ClockCurve.Curve.EndPlace

open Pressure LaurentSeries ActiveClock MomentField IntermediateField Ray

noncomputable section

variable {u : Curve} (v : EndPlace u) {t : ℚ}

def value (u : Curve) (s : Bool) :=
  -(u.K*u.x^2)/(2*c u.n) + (if s then 0 else c u.n)/(2*u.K)

theorem valuation_K : v.o u.K = 2*v.o u.k := by
  rw [K, v.law.pow u.nk]
  norm_num

theorem weak_Y (hk : 0 < v.o u.k) (ht : t ≤ 0) {s : Bool} (hs : s = true ↔ t < 0)
    (hx : OrdGe v.o u.x (t-2*v.o u.k)) :
    Initial v.o u.Y (value u s) (2*t-2*v.o u.k) := by
  have hn := mul_ne_zero two_ne u.cn
  have h₀ := u.nK
  have he : u.Y = value u false + (derivative ℂ u.x - c u.n^2)*(u.K/(2*c u.n)) := by
    rw [value, u.Dx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h₂ := two_ne
    have hν := u.cn
    field_simp
    ring
  have hv : v.o (2*c u.n) = 0 := by rw [v.law.mul _ _ two_ne u.cn, v.ord_two, v.ord_n, add_zero]
  have hν : v.o (c u.n^2) = 0 := by rw [v.law.pow u.cn, v.ord_n, mul_zero]
  have h₁ := v.law.ge_div (v.law.ge_neg
    (v.law.ge_mul (OrdGe.of_eq v.valuation_K) (v.law.ge_pow hx 2))) hn
  rw [hv, Nat.cast_ofNat, show 2*v.o u.k + 2*(t-2*v.o u.k)-0 = 2*t-2*v.o u.k by ring] at h₁
  have h₂ := v.law.ge_div (OrdGe.of_eq v.ord_n) (mul_ne_zero two_ne h₀)
  rw [v.law.mul _ _ two_ne h₀, v.ord_two, v.valuation_K, zero_add] at h₂
  have hd := v.law.ge_sub (v.D_ge u.state.2.2.2.1 hx)
    ((OrdGe.of_eq hν).mono (by linarith))
  have hK := v.law.ge_div (OrdGe.of_eq v.valuation_K) hn
  rw [hv] at hK
  have hr := Higher.of_ge (v.law.ge_mul hd hK)
    (by linarith : 2*t-2*v.o u.k < t-2*v.o u.k+(2*v.o u.k-0))
  rw [he]
  refine ⟨v.law.ge_add (v.law.ge_add h₁ (h₂.mono (by linarith))) hr.ge,?_⟩
  cases s with
  | false => rwa [add_sub_cancel_left]
  | true =>
    have hs' := hs.mp rfl
    convert (Higher.of_ge h₂ (by linarith : 2*t-2*v.o u.k < 0-2*v.o u.k)).add v.law hr using 1
    simp only [value, Bool.false_eq_true, ↓reduceIte]
    ring

theorem weak_bounds (hk : 0 < v.o u.k) (ht : t ≤ 0)
    (hx : OrdGe v.o u.x (t-2*v.o u.k))
    (ha : OrdGe v.o (u.cosMode 1 1) (5*t-6*v.o u.k))
    (hd : OrdGe v.o (u.sinMode 2 2) (9*t-12*v.o u.k)) :
    ∀ i, OrdGe v.o (masked u.d u.s i) (wtAt t (v.o u.k) i) := by
  have hp := (v.initial_p (by linarith) hx).bound
  have hy := (v.weak_Y hk ht (s := decide (t < 0)) (by simp) hx).bound
  intro i
  unfold masked
  split
  · exact OrdGe.zero _
  rename_i hi
  unfold wtAt
  by_cases hl : i < 4 ∨ 25 ≤ i
  · rw [show wt i = 0 by unfold wt; split_ifs <;> omega, Nat.cast_zero, zero_mul]
    rcases (show i = 0 ∨ i = 1 ∨ (i = 2 ∨ i = 3 ∨ 25 ≤ i) by omega) with rfl | rfl | h
    · rw [show cost 0 = -1 from rfl, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add, zero_add]
      exact OrdGe.of_eq rfl
    · rw [jet_k_inv u.hr u.hs, show cost 1 = 1 from rfl, Int.cast_one, one_mul, zero_sub]
      exact OrdGe.of_eq (v.law.inv u.nk)
    · rw [show cost i = 0 by unfold cost; split_ifs <;> omega, Int.cast_zero, zero_mul, sub_zero]
      obtain ⟨a, he⟩ := IntermediateField.mem_bot.mp (jet_const ⊥ u.d u.s _ h)
      rw [← he, algebraMap_C]
      exact v.const _
  by_cases h₅ : i < 12
  · rw [show wt i = 1 by unfold wt; split_ifs <;> omega,
      show cost i = 2 by unfold cost; split_ifs <;> omega, Nat.cast_one, one_mul, Int.cast_ofNat]
    by_cases h₄ : i = 4
    · subst i; exact hx
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    rw [jet_p u.d u.s l (by omega)]
    exact v.jet_ge u.state.2.2.2.2.1 hp l
  by_cases h₆ : i < 19
  · rw [show wt i = 2 by unfold wt; split_ifs <;> omega,
      show cost i = 2 by unfold cost; split_ifs <;> omega, Nat.cast_ofNat, Int.cast_ofNat]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    rw [jet_Y u.d u.s l (by omega)]
    exact v.jet_ge u.state.2.2.2.2.2 hy l
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 by omega) with rfl | rfl | rfl | rfl <;>
    norm_num [wt,cost]
  · exact ha
  · exact (v.phase_bounds (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)).mp ha
  · exact (v.phase_bounds (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)).mpr hd
  · exact hd

end

end QS.ClockCurve.Curve.EndPlace
