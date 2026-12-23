module

public import QS.Lib.ClockPhaseProfiles
public import QS.Lib.ClockPhaseJets
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Read all jets in both charts with t = σ^D, taking σ = k at the
zero and σ = 1/(x-jn/K) at the unit. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
open PressurePlace.Face Pressure
variable {κ D : ℤ} {σ : Ser} {k x p Q : ℂ}

theorem Frame.q (h : Frame u r L) (j : ℂ) : PhaseTest.q u j ∈ rational u :=
  sub_mem h.p (mul_mem (C_mem _ _) h.Y)

def values (u : Curve) (y : ℕ → ℂ) (j k x p Q d : ℂ) :=
  putSign j (amplitudes (profile u y) k x p Q d (-d))

theorem p_slot (u : Curve) (y : ℕ → ℂ) (j k x p Q d : ℂ) (κ D : ℤ) (i : ℕ) (hi : i ≤ 6) :
    cap (weight κ D (-D)) (5+i) = D*(1+i) ∧
    data u j (5+i) = (derivative ℂ)^[i] u.p ∧
    values u y j k x p Q d (5+i) = rise d d p i := by
  refine ⟨?_,?_,?_⟩
  · interval_cases i <;> norm_num [cap,weight] <;> ring
  · rw [data,ite_eq_left (by omega),jet_p _ _ _ hi,← Tilt.taylor_iter]
    rfl
  · interval_cases i <;> rfl

theorem q_slot (u : Curve) (y : ℕ → ℂ) (j k x p Q d : ℂ) (κ D : ℤ) (i : ℕ) (hi : i ≤ 6) :
    cap (weight κ D (-D)) (12+i) = D*(-1+i) ∧
    data u j (12+i) = (derivative ℂ)^[i] (q u j) ∧
    values u y j k x p Q d (12+i) = rise d (-d) Q i := by
  refine ⟨?_,?_,?_⟩
  · interval_cases i <;> norm_num [cap,weight] <;> ring
  · rw [data,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · interval_cases i <;> rfl

theorem slots (h : Frame u r L) (ha : At u v a)
    (hn : σ ≠ 0) (hs : v.small σ) (he : σ^D = t) (ht : t ∈ rational u)
    (ht' : v.small t) (hd : Near v (derivative ℂ t) (-d))
    (hk : Near v (σ^κ * u.k) k) (hk' : k ≠ 0)
    (hx : Near v (t*u.x) x) (hp : Near v (t*u.p) p) (hq : Near v (t⁻¹*q u j) Q) :
    ∃ y, Limits v σ (weight κ D (-D)) (data u j) (values u y j k x p Q d) := by
  have nt : t ≠ 0 := he ▸ zpow_ne_zero _ hn
  obtain ⟨y,hy⟩ := profile_limits ha j
  refine ⟨y,hn,hs,fun i => ?_⟩
  by_cases h₁ : i < 5
  · interval_cases i
    · exact hk
    · change Near v (σ^(-κ) * jetVars u.d u.s 1) k⁻¹
      rw [zpow_neg,jet_k_inv u.hr u.hs,← mul_inv]
      exact hk.inv hk'
    · change Near v (σ^(0:ℤ)*jetVars u.d u.s 2) u.n
      rw [zpow_zero,one_mul,jet_n]
      exact Near.const _ _
    · change Near v (σ^(0:ℤ)*jetVars u.d u.s 3) ((u.d.profiles.n⁻¹ : ℝ) : ℂ)
      rw [zpow_zero,one_mul,jet_n_inv,Complex.ofReal_inv,← map_inv₀]
      exact Near.const _ _
    · change Near v (σ^D * u.x) x
      rwa [he]
  by_cases h₂ : i < 12
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    obtain ⟨hw,hz,hv⟩ := p_slot u y j k x p Q d κ D i (by omega)
    rw [hw,hz,hv,zpow_mul,he]
    simpa only [Int.cast_one,one_mul] using jets ha ht nt ht' hd h.p
      (l := 1) (by rwa [zpow_one]) (b := p) i
  by_cases h₃ : i < 19
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    obtain ⟨hw,hz,hv⟩ := q_slot u y j k x p Q d κ D i (by omega)
    rw [hw,hz,hv,zpow_mul,he]
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using jets ha ht nt ht' hd (h.q j)
      (l := -1) (by rwa [zpow_neg_one]) (b := Q) i
  rw [cap,ite_eq_right h₃,zpow_zero,one_mul]
  by_cases h₄ : i < 25
  · replace h₃ : 19 ≤ i := by omega
    interval_cases i
    · exact Near.const _ _
    all_goals exact near_zero _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 25 ≤ i by omega)
  rw [Nat.add_comm,values,putSign,ite_eq_right (by omega)]
  exact hy (i+25) (by omega)

end
end QS.ClockCurve.Curve.PhaseTest
