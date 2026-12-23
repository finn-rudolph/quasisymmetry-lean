module

public import QS.Lib.ClockEndBalanceBoundedP5
public import QS.Proofs.ClockCurveExclusionFullExclude
import Mathlib.Tactic.NormNum

/-! Local classification with rows through order four, followed by
comparison at all places. The full and slow exclusions are unchanged. -/

public section

namespace QS.ClockCurve.Curve

open Pressure

variable {u : Curve}

namespace EndPlace

variable (v : EndPlace u)

theorem bounded_parameters5 (hk : v.o u.k < 0) (ht : u.T ∈ v.reg) :
    v.small (u.x-c (-Complex.I*u.n)) ∧
    ((u.Half5 ∧ v.index u.k = 1/2) ∨ (u.Matched5 ∧ v.index u.k = 1) ∨
      (u.Calm5 ∧ v.index u.k = 3/4)) :=
  v.stationary_parameters5 Rates.Stationary.third_growth Rates.Stationary.third_leading
    Rates.Stationary.Reverse.verified Full.leadingN hk ht

theorem bounded_pole5 (hk : v.o u.k < 0) (ht : u.T ∈ v.reg) :
    (u.Half5 ∧ BoundedAt v (1/2)) ∨ (u.Matched5 ∧ BoundedAt v 0) ∨
    (u.Calm5 ∧ BoundedAt v (1/4)) := by
  obtain ⟨hx, h⟩ := v.bounded_parameters5 hk ht
  rcases h with ⟨hh, he⟩ | ⟨hm, he⟩ | ⟨hc, he⟩
  · refine .inl ⟨hh, ?_⟩
    simpa only [he, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      show (1:ℂ)-1/2 = 1/2 by norm_num] using
        v.bounded_at hk ht (by rw [he]; norm_num) hx
  · refine .inr (.inl ⟨hm, ?_⟩)
    simpa only [he, Rat.cast_one, sub_self] using v.bounded_at hk ht he.le hx
  · refine .inr (.inr ⟨hc, ?_⟩)
    simpa only [he, Rat.cast_div, Rat.cast_ofNat,
      show (1:ℂ)-3/4 = 1/4 by norm_num] using
        v.bounded_at hk ht (by rw [he]; norm_num) hx

theorem local_type5 (hi : HasIncrementsOn u.d u.J) : LocalType5 v := by
  have hk := v.k_pole hi
  by_cases ht : u.T ∈ v.reg
  · exact (v.bounded_pole5 hk ht).imp id (Or.imp id Or.inl)
  refine .inr (.inr (.inr ?_))
  rcases v.divergent_pole hk ht with h | ⟨t, r, L, h₁, h₂⟩
  · exact .inl h
  exact .inr ⟨r, L, h₁.full h₂⟩

end EndPlace

variable (u)

theorem small_regular5 (h : u.SmallType5) (ha : ¬ u.present 1 1) : u.NoPole := by
  have hh : u.B = 0 ∧ u.C₂₁ = 0 := by
    rcases h with (hm | hm | hm) | hm <;> exact ⟨hm.1, hm.2.1⟩
  intro v hv
  exact le_of_not_gt fun hk => h.no_ordinary (u.ordinary_table ha hh.1 hh.2 v hv hk)

/-- The three conics before using the fifth-order terminal tests.
The pair restrictions distinguish which of them can carry early activity. -/
theorem conics5 (hi : HasIncrementsOn u.d u.J) :
    (u.Half5 ∧ u.Conic (1/2)) ∨ (u.Matched5 ∧ u.Conic 0) ∨ (u.Calm5 ∧ u.Conic (1/4)) := by
  rcases u.classification5 (fun v => v.local_type5 hi) with ⟨h,hb⟩ | ⟨h,hb⟩ | ⟨h,hb⟩ | h | h
  · have hk := u.small_regular5 (.inl (.inl h.1)) h.2.1
    exact .inl ⟨h, u.bounded_conic hb hk u.finite_bounds h.2.1⟩
  · have hk := u.small_regular5 (.inl (.inr (.inr h.1))) h.2.1
    exact .inr (.inl ⟨h, u.bounded_conic hb hk u.finite_bounds h.2.1⟩)
  · have hk := u.small_regular5 (.inr h.1) h.2.1
    exact .inr (.inr ⟨h, u.bounded_conic hb hk u.finite_bounds h.2.1⟩)
  · have hk := u.small_regular (Or.inr (Or.inl h.1)) h.2.1.1
    have ho := hk.clean u.finite_bounds fun _ _ he => (h.2.1.1 he.1).elim
    exact (h.filter hk ho (fun w => w.k_pole hi)).elim
  · exact h.exclude.elim

end QS.ClockCurve.Curve
