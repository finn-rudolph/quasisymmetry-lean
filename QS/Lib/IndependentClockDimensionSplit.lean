module

public import QS.Lib.IndependentClockDimensionAffine
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Split a derivative whose values on E are affine in a free rate u.
These are the Euler and clock partial derivatives in the norm calculation. -/

public section

namespace QS.IndependentClock.AffineOver

open ActiveClock IntermediateField

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {E : IntermediateField F K}
  {u : K} {D : K → K}

theorem unique (hu : u ∉ E) {a b a' b' : E}
    (he : (a : K) * u + b = (a' : K) * u + b') : a = a' ∧ b = b' := by
  have ha : a = a' := by
    by_contra h
    apply hu
    have hn : (a : K) - a' ≠ 0 := sub_ne_zero.mpr (fun h' => h (Subtype.ext h'))
    have hq : ((a : K) - a') * u = (b' : K) - b := by
      linear_combination he
    have hm := E.div_mem (E.sub_mem b'.property b.property) (E.sub_mem a.property a'.property)
    rwa [← hq, mul_div_cancel_left₀ _ hn] at hm
  rw [ha] at he
  exact ⟨ha, Subtype.ext (add_left_cancel he)⟩

/-- Both component maps satisfy the derivation rules separately. -/
theorem split (hD : IsDerivative D) (hu : u ∉ E) (hd : ∀ y ∈ E, AffineOver E u (D y)) :
    ∃ P Q : Derivation ℤ E E, ∀ y : E, D y = (P y : K)*u + Q y := by
  have hex (y : E) : ∃ a b : E, D y = (a : K)*u + b := by
    obtain ⟨a, ha, b, hb, he⟩ := hd _ y.property
    exact ⟨⟨a,ha⟩, ⟨b,hb⟩, he⟩
  choose a b hab using hex
  have hadd (x y : E) : a (x+y) = a x + a y ∧ b (x+y) = b x + b y := by
    apply unique hu
    rw [← hab, IntermediateField.coe_add, hD.add, hab x, hab y, IntermediateField.coe_add, IntermediateField.coe_add]
    ring
  have hmul (x y : E) :
      a (x*y) = x * a y + y * a x ∧ b (x*y) = x * b y + y * b x := by
    apply unique hu
    rw [← hab, IntermediateField.coe_mul, hD.mul, hab x, hab y]
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul]
    ring
  have hz : a 0 = 0 ∧ b 0 = 0 := by
    apply unique hu
    rw [← hab, IntermediateField.coe_zero, hD.zero, zero_mul, zero_add]
  let A : E →+ E := ⟨⟨a,hz.1⟩,fun x y => (hadd x y).1⟩
  let B : E →+ E := ⟨⟨b,hz.2⟩,fun x y => (hadd x y).2⟩
  exact ⟨Derivation.mk' A.toIntLinearMap (fun x y => (hmul x y).1),
    Derivation.mk' B.toIntLinearMap (fun x y => (hmul x y).2), hab⟩

end QS.IndependentClock.AffineOver
