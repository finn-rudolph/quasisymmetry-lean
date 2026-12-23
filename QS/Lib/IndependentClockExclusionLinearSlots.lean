module

public import QS.Lib.IndependentClockExclusionLinearData
public import QS.Lib.IndependentClockExclusionTripleN
public import QS.Lib.IndependentClockExclusionTripleCanon
import QS.Lib.ActiveClockFieldReduced
import QS.Lib.ActiveClockFieldQuadratic
import QS.Lib.ActiveClockFieldBounds
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.Ring

/-! Evaluating the four row expansions at the scalar coefficients
obtained by nonresonance. -/

public section

namespace QS.ClockExclusion.Expansion

open ActiveClock MomentField Parameter TaylorField Site Triple Edge RowLift LaurentSeries

variable {u : Site} {i : Bool} (w : Expansion u i)

theorem units : Units w.env := by
  constructor
  · change c w.t.κ * c w.t.κ⁻¹ = 1
    rw [← map_mul,mul_inv_cancel₀ w.κ_ne,map_one]
  exact mul_inv_cancel₀ u.nz

theorem slots : Slots w.t.toParameter w.env Triple.model := by
  intro n hn
  by_cases hx : n = 4
  · subst n
    rw [show point.w 4 = 1 by decide,zpow_one]
    exact w.s_tilt.valid
  by_cases hp : 5 ≤ n ∧ n < 12
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hp.1
    have hw : point.w (5+j) = ((j+1:ℕ):ℤ) := by
      unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
      split_ifs <;> first | omega | (simp; omega)
    rw [hw,zpow_natCast,Site.jets,jet_p _ _ j (by omega),iter]
    simp only [Triple.model,hx,hp,Nat.add_sub_cancel_left,ite_false]
    exact (w.s_speed.jets w.s_p u.pm j).valid
  by_cases ht : 12 ≤ n ∧ n < 19
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht.1
    have hw : point.w (12+j) = ((j+1:ℕ):ℤ) := by
      unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
      split_ifs <;> first | omega | simp
    rw [hw,zpow_natCast,Site.jets,jet_Y _ _ j (by omega),iter]
    simp only [Triple.model,hx,hp,ht,Nat.add_sub_cancel_left,ite_false]
    exact (w.s_speed.jets w.s_spin u.ym j).valid
  by_cases he : n = 0
  · subst n
    rw [show point.w 0 = 1 by decide,zpow_one,show u.jets 0 = u.k from rfl,w.t.k]
    exact Triple.base _ (Packed.var w.env 0) (C_mem _ _)
  by_cases hi : n = 1
  · subst n
    rw [show point.w 1 = -1 by decide,zpow_neg,zpow_one,u.jet1,← mul_inv,w.t.k,← map_inv₀]
    exact Triple.base _ (Packed.var w.env 1) (C_mem _ _)
  have hz : point.w n = 0 := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
    split_ifs <;> omega
  rw [hz,zpow_zero,mul_one]
  have hej : w.env n = u.jets n := by
    rcases (show n = 2 ∨ n = 3 ∨ 19 ≤ n by omega) with rfl|rfl|hh
    · exact (jet_n _ _).symm
    · exact (jet_n_inv _ _).symm
    exact w.env_high hh
  have hf := Packed.var w.env n
  rw [hej] at hf
  simp only [Triple.model,hx,hp,ht,ite_false]
  exact Triple.base _ hf (u.extra n (by omega))

theorem q : Vanish Q₂ w.env := by
  have hg := unit_q
  simp only [Edge.test,Bool.and_eq_true] at hg
  exact w.slots.zero (d := 4) hg.1 codes_q q_ok u.data.four_rows.1.q

theorem angular : Vanish C₂ w.env := by
  have hg := unit_c
  simp only [Edge.test,Bool.and_eq_true] at hg
  exact w.slots.zero (d := 5) hg.1 codes_c c_ok u.data.four_rows.1.c

theorem m : Vanish M₂ w.env :=
  w.slots.zero (d := 4) (at_point tail_m) codes_m m_ok (tail_zero w.line.toGrowing le_rfl)

theorem n : Vanish N₂ w.env :=
  w.slots.zero (d := 7) (at_point bound_n) codes_n n_ok u.data.four_rows.2

end QS.ClockExclusion.Expansion
