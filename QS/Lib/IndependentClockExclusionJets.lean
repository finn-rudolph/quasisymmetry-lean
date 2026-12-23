module

public import QS.Lib.IndependentClockExclusionHarmonics
public import QS.Lib.IndependentClockExclusionWeight
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds on every slot of the four rows, including both cubic slots. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open Pressure TaylorField LaurentSeries ActiveClock IndependentClock MomentField
open Weight

variable (u : Site) {a b t : ℚ}

theorem extra_clock (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 19 ≤ i) : u.jets i ∈ u.d.pairClockField u.s := by
  by_cases ht : i = 2 ∨ i = 3 ∨ 25 ≤ i
  · exact jet_const _ _ _ _ ht
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact (pair_phases_mem u.data.regular u.data.center (by decide : 1 ≤ 4) (by unfold TransportPairs.slot; decide :
      TransportPairs.slot 1 1)).1
  · exact (pair_phases_mem u.data.regular u.data.center (by decide : 1 ≤ 4) (by unfold TransportPairs.slot; decide :
      TransportPairs.slot 1 1)).2
  · exact (pair_phases_mem u.data.regular u.data.center (by decide : 2 ≤ 4) (by unfold TransportPairs.slot; decide :
      TransportPairs.slot 2 2)).1
  · exact (pair_phases_mem u.data.regular u.data.center (by decide : 2 ≤ 4) (by unfold TransportPairs.slot; decide :
      TransportPairs.slot 2 2)).2
  · exact (pair_phases_mem u.data.regular u.data.center (by decide : 3 ≤ 4) (by unfold TransportPairs.slot; decide :
      TransportPairs.slot 3 1)).1
  · exact (pair_phases_mem u.data.regular u.data.center (by decide : 3 ≤ 4) (by unfold TransportPairs.slot; decide :
      TransportPairs.slot 3 3)).1

theorem extra (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 19 ≤ i) : u.jets i ∈ u.F :=
  u.overClock (u.extra_clock i hi)

theorem jet_ge (ha : 0 ≤ a) (hv : OrdGe u.o u.v (-a)) (hp : OrdGe u.o u.P (-a))
    {f : ℝ → ℝ} (hf : taylorAt f u.s ∈ u.E) (hh : OrdGe u.o (taylorAt f u.s) t) (i : ℕ) :
    OrdGe u.o (taylorAt (deriv^[i] f) u.s) (t - a*i) := by
  have aux (j : ℕ) : taylorAt (deriv^[j] f) u.s ∈ u.E ∧
      OrdGe u.o (taylorAt (deriv^[j] f) u.s) (t - a*j) := by
    induction j with
    | zero => rw [Nat.cast_zero,mul_zero,sub_zero]; exact ⟨hf,hh⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply',taylor_deriv,Nat.cast_succ]
      exact ⟨u.regular _ ih.1,(u.loss ih.1 ih.2 (neg_nonpos.mpr ha) hv hp).mono (by linarith)⟩
  exact (aux i).2

theorem jet_bounds (ha : 0 ≤ a) (hv : OrdGe u.o u.v (-a)) (hp : OrdGe u.o u.P (-a))
    (hx : OrdGe u.o u.x (-a)) (hy : OrdGe u.o u.Y (-b)) (i : ℕ) :
    OrdGe u.o (u.jets i) (-cost a b i) := by
  by_cases he : i = 2 ∨ i = 3 ∨ 19 ≤ i
  · have hc : cost a b i = 0 := by
      unfold cost curvature rate spin
      split_ifs <;> first | omega | simp
    rw [hc,neg_zero]
    exact u.bounded (u.extra i he)
  by_cases he₀ : i = 0
  · subst i
    simpa [cost,curvature,rate,spin] using (OrdGe.of_eq u.ok : OrdGe u.o (u.jets 0) (-1))
  by_cases he₁ : i = 1
  · subst i
    have hi : u.jets 1 = u.k⁻¹ := jet_k_inv u.data.regular u.data.center
    rw [hi]
    exact Or.inr (by rw [u.ho.inv u.kn,u.ok]; simp [cost,curvature,rate,spin])
  by_cases he₄ : i = 4
  · subst i
    rw [show cost a b 4 = a by norm_num [cost,curvature,rate,spin]]
    exact hx
  by_cases hi : i < 12
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    have hh : OrdGe u.o u.p (-a) := by
      simpa only [P,sub_add_cancel] using u.ho.ge_add hp hx
    have hj : cost a b (5+j) = a*(1+j) := by
      unfold cost curvature rate spin
      split_ifs <;> first | omega | (push_cast; ring)
    rw [hj,jets,jet_p _ _ j (by omega)]
    exact (u.jet_ge ha hv hp (f := u.d.pD) u.pm hh j).mono (by linarith)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
  have hj : cost a b (12+j) = a*j+b := by
    unfold cost curvature rate spin
    split_ifs <;> first | omega | (push_cast; ring)
  rw [hj,jets,jet_Y _ _ j (by omega)]
  exact (u.jet_ge ha hv hp (f := u.d.Yc) u.ym hy j).mono (by linarith)

end QS.ClockExclusion.Site
