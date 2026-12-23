module

public import QS.Lib.IndependentClockDimensionRestriction
public import QS.Lib.IndependentClockDimensionSplit
public import QS.Lib.IndependentClockDimensionEuler
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Obtain the free-conic restriction on G from the actual partials. -/

public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] {E R : IntermediateField ℝ K}
  {x : ℕ → K} {D : Derivation ℤ K K}

omit [Algebra ℝ K] in
theorem constant_d (h : Orbit x D) : D (d x) = 0 := by
  have h₂ : D 2 = 0 := by simpa using D.map_natCast 2
  have h₄ : D 4 = 0 := by simpa using D.map_natCast 4
  unfold d
  rw [map_sub, map_add, map_sub, Derivation.leibniz, Derivation.leibniz, h₂, h₄,
    h.model.d_b20,h.model.d_b02,h.model.d_pp]
  simp

omit [Algebra ℝ K] in
theorem constant_I (h : Orbit x D) : D (x 35^2) = 0 := by
  rw [sq, Derivation.leibniz, h.model.d_I2]
  simp

omit [Algebra ℝ K] in
theorem euler_K (h : Orbit x D) : D (k x) = 2*k x*(x 5-x 4) := by
  unfold k
  rw [sq, Derivation.leibniz, smul_eq_mul, h.model.d_k]
  ring

namespace Setup

variable (h : Setup E R x D)
include h

theorem outside : x 5 - x 4 ∉ E := by
  intro hu
  have hz := R.sub_mem h.free.pm (h.free.le hu)
  rw [sub_sub_cancel] at hz
  exact h.trans (algebraic_of_mem hz)

theorem current : x 35^2 ∈ E :=
  pow_mem (h.fixed 35 (by decide) (by decide) (by decide) (by decide)) 2

theorem euler_partials [CharZero K] (P Q : Derivation ℤ E E)
    (hd : ∀ z : E, D z = (P z : K)*(x 5-x 4)+Q z) :
    g x = x 35^2-k x/4 := by
  let G : E := ⟨g x, h.gm⟩
  let U := P G
  let V := P U
  let J := Q G
  let L := Q U + P J
  let T := Q J
  let K₀ : E := ⟨k x, h.km⟩
  let d₀ : E := ⟨d x, h.dm⟩
  let I₀ : E := ⟨x 35^2, h.current⟩
  have hz : NormJets E x D U V J L T := by
    refine ⟨U.property,V.property,J.property,L.property,T.property,hd G,?_⟩
    rw [hd U, hd J]
    unfold L V T
    rw [IntermediateField.coe_add]
    ring
  have h₁ : P K₀ = 2*K₀ := by
    refine (AffineOver.unique h.outside (a := P K₀) (b := Q K₀) (a' := 2*K₀) (b' := 0)
      ?_).1
    rw [← hd, IntermediateField.coe_mul, IntermediateField.coe_zero, add_zero]
    have h₂ : ((2 : E) : K) = 2 := map_ofNat E.subtype 2
    rw [h₂]
    exact euler_K h.orbit
  have zero (z : E) (hz : D z = 0) : P z = 0 := by
    refine (AffineOver.unique h.outside (a := P z) (b := Q z) (a' := 0) (b' := 0) ?_).1
    rw [← hd, hz, IntermediateField.coe_zero, zero_mul, add_zero]
  have hn : K₀ ≠ 0 := fun hv => pow_ne_zero 2
    (left_ne_zero_of_mul (h.orbit.model.guard_k.trans_ne one_ne_zero)) (congrArg Subtype.val hv)
  have hg : G ≠ 0 := fun hv => h.free.ne (congrArg Subtype.val hv)
  obtain ⟨hl,ht⟩ := h.restriction hz
  have num (n : ℕ) [n.AtLeastTwo] :
      ((OfNat.ofNat n : E) : K) = OfNat.ofNat n := map_ofNat E.subtype n
  have sub (a b : E) : ((a-b : E) : K) = (a : K) - b := rfl
  have he : G = I₀-K₀/4 := by
    apply Euler.special P hn hg h₁ (zero d₀ (constant_d h.orbit))
      (zero I₀ (constant_I h.orbit)) (show P G = U from rfl) (show P U = V from rfl)
    · apply Subtype.ext
      simp only [sub, IntermediateField.coe_add, IntermediateField.coe_mul,
        IntermediateField.coe_neg, IntermediateField.coe_div, IntermediateField.coe_zero,
        num 8, num 6, num 4, num 2]
      exact hl
    rcases ht with hΓ | hs
    · left
      apply Subtype.ext
      simp only [sub, IntermediateField.coe_add, IntermediateField.coe_mul,
        IntermediateField.coe_zero, num 4, num 2]
      exact hΓ
    · right
      apply Subtype.ext
      simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_zero,
        num 4, num 2]
      exact hs
  have hh : (G : K) = ((I₀ - K₀ / 4 : E) : K) := congrArg Subtype.val he
  rw [sub, IntermediateField.coe_div, num 4] at hh
  exact hh

theorem special [CharZero K]
    (ha : ∀ z ∈ E, AffineOver E (x 5-x 4) (D z)) : g x = x 35^2-k x/4 := by
  have hd : IsDerivative D := by
    refine ⟨map_add D, fun u v => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨P,Q,he⟩ := AffineOver.split hd h.outside ha
  exact h.euler_partials P Q he

end Setup
end QS.IndependentClock.Conic
