module

public import QS.Lib.IndependentClockDimensionShellProject
public import QS.Lib.IndependentClockDimensionLie
public import QS.Lib.IndependentClockDimensionProjective
import QS.Lib.ShellDirectionClassify

/-! The projective classification uses ten integer Lie equations.
The finite spanning calculation is isolated in `ShellDirectionCut`. -/

public section

namespace QS.IndependentClock.Shell

open Slice Pole.Formula

variable {F S : Type*} [Field F] [CommRing S]

/-- Projective directions on the weighted section b = x + v. Its eight remainders in weight 15
suffice by division on the three parametrizations and the invariant subspace in weight 14. No
change of field is required for the conclusion. -/
theorem ten_jets [CharZero F] (y : ℕ → F) (h₁ : ∃ i ∈ weights, y i = 1)
    (hj : ∀ n : ℕ, n < 10 → value y (Lie.jet n) = 0) :
    (∀ i ∈ coords, IsAlgebraic ℚ (y i)) ∨
      VerticalCone y ∨ AngularCone y ∨ IsotropicCone y :=
  Direction.classify Direction.cut_span h₁ hj

theorem quartic_curves (B : Type*) [Field B] [Algebra B F] [CharZero F]
    {δ : Derivation ℤ S S} {m : S} {y : ℕ → S} (h : System δ y m) (f : S →+* F)
    (h₁ : ∃ i ∈ weights, f (y i) = 1)
    (hv : ¬∀ i ∈ coords, IsAlgebraic B (f (y i))) :
    Curves B (f ∘ y) := by
  have ht : Free B (f ∘ y) := hv
  have hj (n : ℕ) (_ : n < 10) : value (f ∘ y) (Lie.jet n) = 0 := by
    rw [← Lie.map,Lie.zero h,map_zero]
  rcases ten_jets (f ∘ y) h₁ hj with h₀|hV|hA|hI
  · let _ : CharZero B := ⟨fun m n he => by
      have hz := congrArg (algebraMap B F) he
      rw [map_natCast,map_natCast] at hz
      exact CharZero.cast_injective hz⟩
    exact (hv (fun i hi => (h₀ i hi).tower_top B)).elim
  · exact Or.inl (ht.vertical h₁ hV)
  · exact Or.inr (Or.inl (ht.angular h₁ hA))
  exact Or.inr (Or.inr (ht.isotropic h₁ hI))

end QS.IndependentClock.Shell
