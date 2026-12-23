module

public import QS.Lib.IndependentClockDimensionShellM
public import QS.Lib.IndependentClockDimensionShellMembership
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

def Numeric (S : Type*) [CommRing S] := ∀ n : ℕ, n ≠ 0 → IsUnit (n:S)

structure Equations (y : ℕ → S) : Prop where
  radial : 2*y 44 = value y Shell.radial
  angular : 2*y 45 = value y Shell.angular
  tangent : 2*y 46 = value y Shell.tangent
  quartic : value y Shell.quartic = 0

private theorem doubled {a z : S} {m : ℕ} (hu : IsUnit (m:S))
    (h : ((m:S)*2)*a = (m:S)*z) : 2*a = z := by
  rw [mul_assoc] at h
  exact hu.mul_left_cancel h

theorem equations (h : Orbit x D) (l : Lift e x y quadState) (g : Kill π e y)
    (hn : Numeric S) : Equations (π ∘ y) := by
  have lp : Lift e x y pivotState := fun j hj => l _ (List.mem_cons_of_mem _ hj)
  have lr : Lift e x y ratesState := fun j hj => lp _ (List.mem_append_right _ hj)
  have hr := radial_ok.at_zero h lr g (u := y 44) (by rw [h.L_val L_ok];exact l 44 (by decide))
  have hb := angular_ok.at_zero h lr g (u := y 45) (by rw [h.B_val B_ok];exact l 45 (by decide))
  have hd := tangent_ok.at_zero h lp g (u := y 46) (by rw [h.DL_val];exact l 46 (by decide))
  have hm := scalar_ok.at_zero h l g (u := 0) (by
    have hz : Gives x scalar (0*x 43) := (show Gives x M 0 from fun _ => h.M_eq).mul (Packed.var x 43)
    rw [hz (scalar_ok.ok 0 (by decide)),zero_mul,mul_zero]; rfl)
  have ha : 2*π (y 44) = value (π ∘ y) radial := by
    apply doubled (hn 12 (by decide))
    norm_num [value] at hr ⊢
    exact hr
  have hw : 2*π (y 45) = value (π ∘ y) angular := by
    apply doubled (hn 288 (by decide))
    norm_num [value] at hb ⊢
    exact hb
  have hu : 2*π (y 46) = value (π ∘ y) tangent := by
    apply doubled (hn 12 (by decide))
    norm_num [value] at hd ⊢
    exact hd
  refine ⟨ha,hw,hu,?_⟩
  have h₀ : y 0*y 1 = 1 := by
    apply Subtype.ext
    rw [Subring.coe_mul,l 0 (by decide),l 1 (by decide)]
    simpa [point,order,Pole.up,grade] using h.model.guard_k
  have hi : IsUnit (π (y 1)) := (isUnit_iff_exists_inv.mpr
    ⟨y 0,(mul_comm _ _).trans h₀⟩).map π
  have he (j : ℕ) (v : Term) (hj : 2*π (y j) = value (π ∘ y) v) :
      value (π ∘ y) (offset j v) = 0 := by simp [offset,value,hj]
  rw [map_zero,mul_zero] at hm
  simp only [reduced,add,mul,value,he 44 _ ha,he 45 _ hw,he 46 _ hu,mul_zero,add_zero,
    Function.comp_apply] at hm
  have h₁ := (hi.pow 2).mul_right_eq_zero.mp hm.symm
  apply (hn 3456 (by decide)).mul_right_eq_zero.mp
  simpa using h₁

end QS.IndependentClock.Shell
