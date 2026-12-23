module

import QS.Proofs.SliceDriftDimension
public import QS.Proofs.SliceDriftDependence
public import QS.Proofs.SliceDriftPoles
public import QS.Proofs.TaylorFieldMixedArc
import QS.Proofs.PeriodicMomentIdentities
import QS.Proofs.MomentFieldChain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FunProp

/-!
# Reading the drift conclusion at a real point

The analogue of `MomentFieldChain` and `TaylorFieldMixedArc` for `BinormalSliceRigidity`. No
analyticity or periodicity is used. Each chosen center lies in an open interval where all
equations hold.
-/

@[expose] public section

namespace QS.SliceDrift

open QS.MomentField QS.PeriodicMoment

section
variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K} {I : K}
  {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : K}

/-- In a differential field with constants `ℝ + ℝi`, on a mixed arc with a
nonconstant forcing polynomial the first moment is constant. -/
theorem field_mixed_arc_S_const [hK : CharZero K] (hC : IsComplexConstants D I)
    (h : DriftArc D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m) (hE : 0 < E) (hw : w ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0) (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) :
    D (fS D E x y) = 0 := by
  obtain ⟨hh, hs⟩ := h.exists_state hC.deriv hw hr
  exact hs.dS_eq_zero_of_dependent hC hE hx hy hr hp
    (hs.not_algebraicIndependent_mw hC hx hy hr hp
      (hs.not_algebraicIndependent_wpm hC hx hy hr hp) (hs.isAlgebraic_h hC.I_sq hy hr))

end

open Filter Topology TaylorField
open scoped ContDiff


/-! ### Taylor series at a real center -/

section Taylor

open PowerSeries

variable {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : ℝ → ℝ} {s₀ : ℝ}
/-- The Taylor series at any center of a mixed arc satisfy the formal system in `ℝ⟦X⟧`. -/
theorem isMixedArcSystem_taylor {a b : ℝ}
    (hw : ContDiff ℝ ∞ w) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hm : ContDiff ℝ ∞ m)
    (hpos : ∀ s ∈ Set.Ioo a b, 0 < w s)
    (hwd : ∀ s ∈ Set.Ioo a b, deriv w s = 2 * w s * x s)
    (hmd : ∀ s ∈ Set.Ioo a b, deriv m s = 1 + 2 * y s / w s)
    (hen : ∀ s ∈ Set.Ioo a b, Moments.r x y s = E - w s / 4)
    (h1 : ∀ s ∈ Set.Ioo a b, deriv (deriv (Moments.S E x y)) s =
      w s * (p₁ + 2 * p₂ * m s + p₃ * (m s ^ 2 + (w s)⁻¹ ^ 2)) - α)
    (h2 : ∀ s ∈ Set.Ioo a b, deriv (Moments.T E g lam Cc w x y m) s =
      w s * (p₀ + 2 * p₁ * m s + p₂ * (m s ^ 2 + (w s)⁻¹ ^ 2)) - β - deriv (Moments.S E x y) s)
    (hs₀ : s₀ ∈ Set.Ioo a b) :
    DriftArc (d⁄dX) E g lam Cc α β p₀ p₁ p₂ p₃ (taylorSeries w s₀) (taylorSeries x s₀)
      (taylorSeries y s₀) (taylorSeries m s₀) := by
  have hU : Set.Ioo a b ∈ 𝓝 s₀ := isOpen_Ioo.mem_nhds hs₀
  have hw0 : w s₀ ≠ 0 := (hpos s₀ hs₀).ne'
  have hw' : ContDiffAt ℝ ∞ w s₀ := hw.contDiffAt
  have hx' : ContDiffAt ℝ ∞ x s₀ := hx.contDiffAt
  have hy' : ContDiffAt ℝ ∞ y s₀ := hy.contDiffAt
  have hm' : ContDiffAt ℝ ∞ m s₀ := hm.contDiffAt
  have hS : ContDiffAt ℝ ∞ (Moments.S E x y) s₀ := (smooth_S_of hx hy).contDiffAt
  have hS' := contDiffAt_deriv hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := taylorSeries_eq_of_eqOn hU hwd
    simp (disch := first | assumption | fun_prop (disch := assumption)) only [taylorSeries_mul,
      taylorSeries_const, taylorSeries_deriv] at h
    simpa only [map_ofNat] using h
  · have h := taylorSeries_eq_of_eqOn hU hmd
    simp (disch := first | assumption | fun_prop (disch := assumption)) only [taylorSeries_mul,
      taylorSeries_add, taylorSeries_const, taylorSeries_deriv, taylorSeries_div] at h
    simpa only [map_ofNat, map_one] using h
  · have h := taylorSeries_eq_of_eqOn hU hen
    have e : Moments.r x y = fun s => x s ^ 2 + y s ^ 2 := rfl
    rw [e] at h
    simp (disch := first | assumption | fun_prop (disch := assumption)) only [taylorSeries_add,
      taylorSeries_sub, taylorSeries_pow, taylorSeries_const, taylorSeries_div_const] at h
    simpa only [PowerSeries.algebraMap_eq] using h
  · have h := taylorSeries_eq_of_eqOn hU h1
    simp (disch := first | assumption | fun_prop (disch := assumption)) only [taylorSeries_add,
      taylorSeries_sub, taylorSeries_mul, taylorSeries_pow, taylorSeries_const, taylorSeries_inv,
      taylorSeries_deriv, taylorSeries_S hx' hy'] at h
    simpa only [PowerSeries.algebraMap_eq, map_mul, map_ofNat] using h
  · have h := taylorSeries_eq_of_eqOn hU h2
    simp (disch := first | assumption | fun_prop (disch := assumption)) only [taylorSeries_add,
      taylorSeries_sub, taylorSeries_mul, taylorSeries_pow, taylorSeries_const, taylorSeries_inv,
      taylorSeries_deriv, taylorSeries_S hx' hy', taylorSeries_T hw' hx' hy' hm' hS hw0] at h
    simpa only [PowerSeries.algebraMap_eq, map_mul, map_ofNat] using h

/-- First moment in the real power series, via the injection into complex Laurent series. -/
theorem formal_mixed_arc_S_const {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : ℝ⟦X⟧}
    (h : DriftArc (d⁄dX) E g lam Cc α β p₀ p₁ p₂ p₃ w x y m) (hE : 0 < E)
    (hw : 0 < constantCoeff w) (hx : constantCoeff x ≠ 0) (hy : constantCoeff y ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) :
    d⁄dX (fS (d⁄dX) E x y) = 0 := by
  have hw0 : constantCoeff w ≠ 0 := hw.ne'
  have ne : ∀ {q : ℝ⟦X⟧}, constantCoeff q ≠ 0 → q ≠ 0 := fun hq h0 => hq (by rw [h0, map_zero])
  have hD : ∀ q : ℝ⟦X⟧, realToLaurent (d⁄dX q) = LaurentSeries.derivative ℂ (realToLaurent q) :=
    fun q => (derivative_realToLaurent q).symm
  have hsys := h.map realToLaurent hD realToLaurent_algebraMap (realToLaurent_inv hw0)
  have key := field_mixed_arc_S_const
    (hK := charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective)
    laurent_isComplexConstants hsys hE (realToLaurent_ne_zero (ne hw0))
    (realToLaurent_ne_zero (ne hx)) (realToLaurent_ne_zero (ne hy))
    (realToLaurent_sq_add_sq_ne_zero fun h0 => ne hx h0.1) hp
  rw [← map_fS realToLaurent hD realToLaurent_algebraMap, ← hD] at key
  exact realToLaurent_injective (key.trans (map_zero _).symm)


/-- Recover the derivative of S at each point from the degree-zero term. -/
theorem mixed_arc_S_const_of_formal (E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ) (w x y m : ℝ → ℝ)
    (a b : ℝ) (hw : ContDiff ℝ ∞ w) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hm : ContDiff ℝ ∞ m) (hE : 0 < E) (hpos : ∀ s ∈ Set.Ioo a b, 0 < w s)
    (hwd : ∀ s ∈ Set.Ioo a b, deriv w s = 2 * w s * x s)
    (hmd : ∀ s ∈ Set.Ioo a b, deriv m s = 1 + 2 * y s / w s)
    (hen : ∀ s ∈ Set.Ioo a b, Moments.r x y s = E - w s / 4)
    (h1 : ∀ s ∈ Set.Ioo a b, deriv (deriv (Moments.S E x y)) s =
      w s * (p₁ + 2 * p₂ * m s + p₃ * (m s ^ 2 + (w s)⁻¹ ^ 2)) - α)
    (h2 : ∀ s ∈ Set.Ioo a b, deriv (Moments.T E g lam Cc w x y m) s =
      w s * (p₀ + 2 * p₁ * m s + p₂ * (m s ^ 2 + (w s)⁻¹ ^ 2)) - β - deriv (Moments.S E x y) s)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (_hab : a < b)
    (hxy : ∀ s ∈ Set.Ioo a b, x s ≠ 0 ∧ y s ≠ 0) :
    ∀ s ∈ Set.Ioo a b, deriv (Moments.S E x y) s = 0 := by
  intro s hs
  have hsys := isMixedArcSystem_taylor hw hx hy hm hpos hwd hmd hen h1 h2 hs
  have h := formal_mixed_arc_S_const hsys hE (by simpa using hpos s hs)
    (by simpa using (hxy s hs).1) (by simpa using (hxy s hs).2) hp
  rw [← taylorSeries_S hx.contDiffAt hy.contDiffAt, ← taylorSeries_deriv] at h
  exact eq_zero_of_taylorSeries_eq_zero h


end Taylor

end QS.SliceDrift
