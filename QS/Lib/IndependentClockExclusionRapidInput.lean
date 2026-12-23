module

public import QS.Lib.IndependentClockExclusionRapidSeries
import QS.Lib.ActiveClockFieldQuadratic
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Ring

/-! All normalized slots belong to the subring on which power
series development is defined. -/

@[expose] public section

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField Site Parameter Edge LaurentSeries TaylorField

noncomputable section

variable {u : Site} (w : Rapid u)

theorem p0 : u.p*w.z ∈ u.reg := by
  rw [show u.p*w.z = w.X+w.V by unfold X V P; ring]
  exact add_mem w.X₀.property w.V₀.property

theorem jet_reg {x : Ser} (hx : x*w.z ∈ u.reg) (j : ℕ) : w.toParameter.jet x j ∈ u.reg := by
  induction j with
  | zero => simpa only [jet,Function.iterate_zero_apply,Nat.zero_add,pow_one] using hx
  | succ j ih =>
    rw [Parameter.recur]
    exact add_mem (mul_mem (u.Δ ⟨_,ih⟩).property w.Z.property)
      (mul_mem (u.scalar (j+1)).property (mul_mem w.V₀.property ih))

theorem slot_mem (n : ℕ) : u.jets n*w.z^point.w n ∈ u.reg := by
  by_cases he : n = 0
  · subst n
    rw [show point.w 0 = 1 by decide,zpow_one,show u.jets 0 = u.k from rfl,w.k]
    exact (u.scalar _).property
  by_cases hi : n = 1
  · subst n
    rw [show point.w 1 = -1 by decide,zpow_neg,zpow_one,u.jet1,← mul_inv,w.k,← map_inv₀]
    exact (u.scalar _).property
  by_cases hx : n = 4
  · subst n
    rw [show point.w 4 = 1 by decide,zpow_one]
    exact w.X₀.property
  by_cases hp : 5 ≤ n ∧ n < 12
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hp.1
    have hw : point.w (5+j) = ((j+1:ℕ):ℤ) := by
      unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
      split_ifs <;> first | omega | (simp; omega)
    rw [hw,zpow_natCast,Site.jets,jet_p _ _ j (by omega),iter]
    exact w.jet_reg w.p0 j
  by_cases ht : 12 ≤ n ∧ n < 19
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht.1
    have hw : point.w (12+j) = ((j+1:ℕ):ℤ) := by
      unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
      split_ifs <;> first | omega | simp
    rw [hw,zpow_natCast,Site.jets,jet_Y _ _ j (by omega),iter]
    exact w.jet_reg w.U₀.property j
  have hz : point.w n = 0 := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
    split_ifs <;> omega
  rw [hz,zpow_zero,mul_one]
  exact u.clock_mem (u.extra_clock n (by omega))

def input (n : ℕ) : u.Reg := ⟨_,w.slot_mem n⟩

def prop (p : u.Reg) (n : ℕ) := u.Δ p*w.Z + u.scalar (n+1)*(w.V₀*p)

theorem step {n : ℕ} (hn : n < 6) (k : ℕ) (hk : k = 5 ∨ k = 12) :
    w.input (k+(n+1)) = w.prop (w.input (k+n)) n := by
  apply Subtype.ext
  have hw (j : ℕ) (hj : j ≤ 6) : point.w (k+j) = ((j+1:ℕ):ℤ) := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
    split_ifs <;> first | omega | (simp; omega)
  change u.jets _*w.z^point.w _ =
    diff (u.jets _*w.z^point.w _)*w.z+c (n+1:ℂ)*(w.V*(u.jets _*w.z^point.w _))
  rw [hw (n+1) hn,hw n hn.le,zpow_natCast,zpow_natCast]
  rcases hk with rfl|rfl
  · rw [Site.jets,jet_p _ _ _ hn,jet_p _ _ _ hn.le,iter,iter]
    exact w.toParameter.recur u.p n
  rw [Site.jets,jet_Y _ _ _ hn,jet_Y _ _ _ hn.le,iter,iter]
  exact w.toParameter.recur u.Y n

end
end QS.ClockExclusion.Rapid
