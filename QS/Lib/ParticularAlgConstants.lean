module

public import QS.Lib.ParticularAlgSpecialize
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Ring

/-! The degree-zero field of the fast surface. If the logarithmic
derivation is nonzero, all its constants are complex. -/

@[expose] public section

namespace QS.ParticularAlg.Fast

open Polynomial

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {L : Derivation ℂ F F}
  {x y : F}

/-- Transcendence degree at most one, in the form needed here. -/
def DegreeOne (F : Type) [Field F] [Algebra ℂ F] : Prop :=
  ∀ x : F, Transcendental ℂ x → ∀ y : F, IsAlgebraic (IntermediateField.adjoin ℂ {x}) y

theorem complex_of_algebraic (hx : IsAlgebraic ℂ x) : ∃ c : ℂ, algebraMap ℂ F c = x := by
  have h : x ∈ algebraicClosure ℂ F := mem_algebraicClosure_iff.mpr hx
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ F)] at h
  exact h

theorem kill_field (hx : L x = 0) (hy : y ∈ IntermediateField.adjoin ℂ {x}) : L y = 0 := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y h =>
    obtain rfl : y = x := h
    exact hx
  | algebraMap c => exact L.map_algebraMap c
  | add a b _ _ ha hb => rw [map_add, ha, hb, zero_add]
  | mul a b _ _ ha hb => rw [L.leibniz, ha, hb, smul_zero, smul_zero, zero_add]
  | inv a _ ha => rw [L.leibniz_inv, ha, smul_zero]

theorem kill_polynomial (hx : L x = 0) (y : F) (p : (IntermediateField.adjoin ℂ {x})[X]) :
    L (aeval y p) = aeval y (derivative p) * L y := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, derivative_C, map_zero, zero_mul]
    exact kill_field hx a.property
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add,
      map_mul (aeval y) _ X, map_mul (aeval y) _ X, aeval_X, L.leibniz, ih, smul_eq_mul,
      smul_eq_mul]
    ring

theorem DegreeOne.scalar (ht : DegreeOne F) (hx : L x = 0) (hy : L y ≠ 0) :
    ∃ c : ℂ, algebraMap ℂ F c = x := by
  apply complex_of_algebraic
  by_contra h
  let K := IntermediateField.adjoin ℂ {x}
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hu := (ht _ h y).isIntegral
  have h₀ : aeval y (minpoly K y) = 0 := minpoly.aeval _ _
  have hd : aeval y (derivative (minpoly K y)) ≠ 0 :=
    (minpoly.irreducible hu).separable.aeval_derivative_ne_zero h₀
  have he := kill_polynomial hx y (minpoly K y)
  rw [h₀, map_zero] at he
  exact mul_ne_zero hd hy he.symm

theorem DegreeOne.affine {Z R : F} (ht : DegreeOne F)
    (hz : L (L Z) = 0) (hn : L Z ≠ 0) (hr : L (L R) = 0) :
    ∃ a b : ℂ, R = algebraMap ℂ F a * Z + algebraMap ℂ F b := by
  have hd : L (L R / L Z) = 0 := by
    rw [L.leibniz_div, hz, hr]
    simp
  obtain ⟨a,ha⟩ := ht.scalar hd hn
  have h₀ : L (R - algebraMap ℂ F a * Z) = 0 := by
    rw [map_sub, L.leibniz, L.map_algebraMap, smul_zero, add_zero, smul_eq_mul, ha,
      div_mul_cancel₀ _ hn, sub_self]
  obtain ⟨b,hb⟩ := ht.scalar h₀ hn
  exact ⟨a,b,by rw [hb]; ring⟩

end

end QS.ParticularAlg.Fast
