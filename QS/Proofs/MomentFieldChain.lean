module

public import QS.Proofs.MomentFieldDependence
public import QS.Proofs.MomentFieldDegree
public import QS.Proofs.MomentFieldPoles
public import QS.Lib.TaylorFieldLaurent

/-!
# Constancy of the first moment in a differential field, and in `ℂ⸨X⸩`

* `field_mixed_arc_S_const`: in any field with a derivation whose constants are `ℝ + ℝi`, the
  mixed-arc system with `w, x, y, x² + y² ≠ 0` and a nonconstant forcing polynomial has
  `D S = 0`. The proof combines `MomentFieldDimension`, `MomentFieldDependence` and
  `MomentFieldPoles`.
* `laurent_isComplexConstants`: `ℂ⸨X⸩` with the ordinary derivative and `i = C √-1` is such a
  field (Leibniz rule and constants).
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField QS.TaylorField
open scoped LaurentSeries

variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K} {I : K}
  {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : K}

/-- In a differential field with constants `ℝ + ℝi`: on a mixed arc with a
nonconstant forcing polynomial the first moment is constant. -/
theorem field_mixed_arc_S_const [hK : CharZero K] (hC : IsComplexConstants D I)
    (h : IsMixedArcSystem D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m) (hE : 0 < E) (hw : w ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0) (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) :
    D (fS D E x y) = 0 := by
  obtain ⟨hh, hs⟩ := h.exists_state hC.deriv hw hr
  exact hs.dS_eq_zero_of_dependent hC hE hx hy hr hp
    (hs.not_algebraicIndependent_mw hC hE hx hy hr hp
      (hs.not_algebraicIndependent_wpm hC hx hy hr hp) (hs.isAlgebraic_h hC.I_sq hy hr))

/-- `algebraMap ℝ ℂ⸨X⸩ r` is the constant series `r`. -/
theorem laurent_algebraMap_real (r : ℝ) : algebraMap ℝ ℂ⸨X⸩ r = HahnSeries.C (r : ℂ) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  rfl

/-- `ℂ⸨X⸩` with the ordinary derivative has constants `ℝ + ℝi`, `i = C √-1`. -/
theorem laurent_isComplexConstants :
    IsComplexConstants (LaurentSeries.derivative ℂ (V := ℂ)) (HahnSeries.C Complex.I : ℂ⸨X⸩) where
  deriv :=
    { add := fun a b => map_add _ a b
      mul := fun a b => derivative_mul a b
      const := fun c => by
        rw [← realToLaurent_algebraMap, derivative_realToLaurent, PowerSeries.algebraMap_eq,
          PowerSeries.derivative_C, map_zero] }
  I_sq := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  deriv_I := derivative_C Complex.I
  const := fun f hf => by
    refine ⟨(f.coeff 0).re, (f.coeff 0).im, ?_⟩
    rw [laurent_algebraMap_real, laurent_algebraMap_real, ← map_mul, ← map_add,
      Complex.re_add_im]
    exact (derivative_eq_zero_iff f).mp hf

end QS.PeriodicMoment
