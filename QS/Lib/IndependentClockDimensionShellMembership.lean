module

public import QS.Lib.IndependentClockDimensionShellChecks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The checked comparisons give membership of the pivots in any
test subring containing the scaled state and 1/24. On specialization
they give the four homogeneous equations without any division by
a normalized component of the norm. -/

@[expose] public section

namespace QS.IndependentClock.Shell

open ActiveClock ActiveClock.Polar ActiveClock.Packed Pole.Formula

variable {K S : Type*} [Field K] [CommRing S] {R : Subring K}
  {q : Packed} {f : Term} {k d : ℕ} {is : List ℕ} {e : R}
  {y : ℕ → R} {x : ℕ → K} {D : Derivation ℤ K K} {π : R →+* S}

namespace Verified

variable (w : Verified q k d is f) (h : Orbit x D)
include w h

theorem identity (l : Lift e x y is) :
    (24:K)^k*(e.val^d*val x q) = (scaledVal e y d (lower q k)).val := by
  rw [← scaled_val l w.test,lower_val h.guard _ _ w.ok,mul_left_comm]

theorem mem [CharZero K] (hc : (24:K)⁻¹ ∈ R)
    (hm : Contains R (point e.val x) is) : e.val^d*val x q ∈ R := by
  obtain ⟨y,hy⟩ := lift_of hm
  have hh := w.identity h hy
  have ha := R.mul_mem (pow_mem hc k) (scaledVal e y d (lower q k)).property
  rw [← hh,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num : (24:K) ≠ 0))] at ha
  exact ha

theorem at_zero (l : Lift e x y is) (g : Kill π e y)
    {u : R} (hu : u.val = e.val^d*val x q) :
    (24:S)^k*π u = value (π ∘ y) f := by
  have hh : (24:R)^k*u = scaledVal e y d (lower q k) := by
    apply Subtype.ext
    rw [Subring.coe_mul,Subring.coe_pow,hu,
      show (24:R).val = (24:K) from map_ofNat R.subtype 24]
    exact w.identity h l
  have he := congrArg π hh
  rw [map_mul,map_pow,map_ofNat,collapse g w.test,Packed.check_eq _ w.check] at he
  exact he.trans (sound _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp w.check).1).2)

end Verified

theorem pivots [CharZero K] (h : Orbit x D) (hc : (24:K)⁻¹ ∈ R)
    (hm : Contains R (point e.val x) ratesState) : Contains R (point e.val x) quadState := by
  have hp : Contains R (point e.val x) pivotState := by
    intro j hj
    simp only [pivotState,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with (rfl|rfl)|hj
    · have hh := radial_ok.mem h hc hm
      rw [h.L_val L_ok] at hh
      exact hh
    · have hh := angular_ok.mem h hc hm
      rw [h.B_val B_ok] at hh
      exact hh
    exact hm _ hj
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · have hh := tangent_ok.mem h hc hp
    rw [h.DL_val] at hh
    exact hh
  exact hp _ hj

end QS.IndependentClock.Shell
