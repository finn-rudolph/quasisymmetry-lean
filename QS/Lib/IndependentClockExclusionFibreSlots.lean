module

public import QS.Lib.IndependentClockExclusionFibreEnd
public import QS.Lib.IndependentClockExclusionHeavyEnd
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale the slow jets before reduction. The operator on the
spin jets is D + U − X and does not require a nonzero spin. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open Pressure ActiveClock MomentField Edge LaurentSeries TaylorField PressurePlace.Face

noncomputable section

theorem Good.pow {u : Site} {x : Ser} (hx : u.Good x) (i : ℕ) : u.Good (x^i) := by
  induction i with
  | zero => rw [pow_zero];exact u.good_base (one_mem _)
  | succ i ih => rw [pow_succ];exact ih.mul hx

namespace Fibre

variable {u : Site} (f : Fibre u)

theorem jets_mem (i : ℕ) : u.jets i ∈ u.E := by
  by_cases he : i = 2 ∨ i = 3 ∨ 19 ≤ i
  · exact u.coeff_mem (u.extra i he)
  by_cases hk : i = 0
  · subst i; exact u.state_k
  by_cases hi : i = 1
  · subst i; rw [u.jet1];exact inv_mem u.state_k
  by_cases hx : i = 4
  · subst i; exact u.xm
  have hh {g : ℝ → ℝ} (h : taylorAt g u.s ∈ u.E) (j : ℕ) :
      taylorAt (deriv^[j] g) u.s ∈ u.E := by
    induction j with
    | zero => exact h
    | succ j ih => rw [Function.iterate_succ_apply',taylor_deriv];exact u.regular _ ih
  by_cases hp : i < 12
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    rw [jets,jet_p _ _ _ (by omega)]
    exact hh u.pm j
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
  rw [jets,jet_Y _ _ _ (by omega)]
  exact hh u.ym j

theorem H_ord (u : Site) : u.o u.H = 1 := by rw [H,u.ho.inv u.kn,u.ok,neg_neg]
theorem H_ne (u : Site) : u.H ≠ 0 := inv_ne_zero u.kn
theorem H_good (u : Site) : u.Good u.H :=
  ⟨inv_mem u.state_k,.inr (by rw [H_ord];norm_num)⟩

include f in
theorem good_slot (i : ℕ) : u.Good (u.jets i*u.H^Edge.base.w i) := by
  refine ⟨mul_mem (jets_mem i) (zpow_mem (H_good u).1 _),?_⟩
  have hb := u.jet_bounds (a := 0) (b := 1) le_rfl (by simpa using u.slow_drift f.slow)
    (by simpa using f.slow.speed) (by simpa using f.slow.tilt) f.spin i
  have ht := MomentField.Puiseux.ord_zpow u.ho (H_ne u) (Edge.base.w i)
  apply (u.ho.ge_mul hb (OrdGe.of_eq ht)).mono
  rw [H_ord]
  unfold Edge.base Edge.Vertex.w Weight.cost
  simp

def slot (i : ℕ) : u.Loc := u.lift _ (f.good_slot i).1 (f.good_slot i).2

def coord (i : ℕ) := u.red (f.slot i)

theorem coord_eq (i : ℕ) : f.coord i = u.ρ (u.jets i*u.H^Edge.base.w i) :=
  (f.good_slot i).value.symm

theorem slot_eq (i : ℕ) : u.germ (f.slot i) = u.jets i*u.H^Edge.base.w i := rfl

theorem coord_zero : f.coord 0 = 1 := by
  rw [f.coord_eq,show Edge.base.w 0 = 1 by decide,zpow_one,show u.jets 0 = u.k from rfl,
    H,mul_inv_cancel₀ u.kn,u.ρ_one]

theorem coord_one : f.coord 1 = 1 := by
  rw [f.coord_eq,show Edge.base.w 1 = -1 by decide,zpow_neg,zpow_one,u.jet1,H,
    mul_inv_cancel₀ (inv_ne_zero u.kn),u.ρ_one]

theorem coord_other {i : ℕ} (h : 2 ≤ i ∧ i < 12 ∨ 19 ≤ i) :
    f.coord i = u.ρ (u.jets i) := by
  have hw : Edge.base.w i = 0 := by
    unfold Edge.base Edge.Vertex.w Weight.curvature Weight.rate Weight.spin
    split_ifs <;> simp <;> omega
  rw [f.coord_eq,hw,zpow_zero,mul_one]

theorem coord_Y {i : ℕ} (h : 12 ≤ i ∧ i < 19) :
    f.coord i = u.ρ (u.jets i*u.H) := by
  have hw : Edge.base.w i = 1 := by
    unfold Edge.base Edge.Vertex.w Weight.curvature Weight.rate Weight.spin
    split_ifs <;> simp <;> omega
  rw [f.coord_eq,hw,zpow_one]

end Fibre
end
end QS.ClockExclusion.Site
