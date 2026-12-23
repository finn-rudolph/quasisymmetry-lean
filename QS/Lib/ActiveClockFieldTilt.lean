module

public import QS.Lib.ActiveClockFieldQuadratic
public import QS.Lib.ActiveClockFieldRecovery
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Tilt projection, including the constant curvature branch

If tilt remained transcendental even after adjoining the clock, Q₂ would
force constant curvature and Y algebraic over the curvature field alone.
Riccati would then close the relative algebraic closure after adjoining x.
Recovering the clock from the terminal rows contradicts exchange.
-/

public section

namespace QS.ActiveClock

open Pressure LaurentSeries IntermediateField

theorem algebraic_exchange {F K : Type*} [Field F] [Field K] [Algebra F K]
    {S : Set K} {x u : K} (hu : Transcendental (adjoin F S) u)
    (hx : IsAlgebraic (adjoin F (insert x S)) u) :
    IsAlgebraic (adjoin F (insert u S)) x := by
  have hm {T : Set K} {z : K} :
      z ∈ (AlgebraicIndependent.matroid F K).closure T ↔ IsAlgebraic (adjoin F T) z := by
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure, IntermediateField.isAlgebraic_adjoin_iff]
  exact hm.mp (Matroid.mem_closure_insert (fun h => hu (hm.mp h)) (hm.mpr hx))

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

theorem sigma_mem (hr : d.RegularOn J) {E : IntermediateField ℂ ℂ⸨X⸩}
    (hx : taylorAt d.x s ∈ E) : taylorAt d.σ s ∈ E := by
  have hn := neg_ne_zero.mpr (HahnSeries.C_ne_zero (Γ := ℤ) (Complex.ofReal_ne_zero.mpr hr.transverse))
  have hm := E.div_mem hx (E.neg_mem (C_mem E (d.profiles.n : ℂ)))
  rw [x_eq, mul_div_cancel_left₀ _ hn] at hm
  exact hm

theorem clock_of_Y (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (hi : HasIncrementsOn d J) (hr2 : 2 ≤ r) (hr4 : r ≤ 4)
    (h : TaylorRowsThrough d s r) (ha : d.ActiveThroughAt s r)
    (hy : IsAlgebraic (d.curvatureField s) (taylorAt d.Yc s)) :
    IsAlgebraic (adjoin ℂ (insert (taylorAt d.x s) (Set.range (derivativeSeries d.k s))))
      (d.clockAt s) := by
  let S := insert (taylorAt d.x s) (Set.range (derivativeSeries d.k s))
  let B := adjoin ℂ S
  let E := (algebraicClosure B ℂ⸨X⸩).restrictScalars ℂ
  have hl : d.curvatureField s ≤ B :=
    adjoin_le_iff.mpr ((Set.subset_insert _ _).trans (subset_adjoin ℂ _))
  have he : B ≤ E := fun _ hm => mem_algebraicClosure_iff.mpr (algebraic_of_mem hm)
  have hk := hl (k_mem d s)
  have hx : taylorAt d.x s ∈ B := subset_adjoin ℂ _ (Set.mem_insert _ _)
  apply clock_of_state hr hc hs hi h hr2 hr4 ha _ hk (algebraic_of_mem (sigma_mem hr hx))
  apply D_algebraic_adjoin laurentD D_const
  rintro _ (rfl | h')
  · have hy' : taylorAt d.Yc s ∈ E := mem_algebraicClosure_iff.mpr (algebraic_mono hl hy)
    rw [D_x hr hs h]
    exact E.add_mem (E.add_mem (pow_mem (he hx) _) (E.mul_mem (pow_mem (C_mem E _) _)
      (E.sub_mem E.one_mem (E.inv_mem (pow_mem (he hk) _)))))
      (E.div_mem (E.mul_mem (E.mul_mem (ofNat_mem E 2) (C_mem E _)) hy') (pow_mem (he hk) _))
  · exact he (hl (curvature_D_mem d s _ (subset_adjoin ℂ _ h')))

/-- Tilt projection for constant and varying curvature, assuming only the Y projection. -/
theorem tilt_projection (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (hi : HasIncrementsOn d J) (hr2 : 2 ≤ r) (hr4 : r ≤ 4)
    (h : TaylorRowsThrough d s r) (ha : d.ActiveThroughAt s r) (he : PilotEquations d s)
    (hy : IsAlgebraic (d.curvatureClockField s) (taylorAt d.Yc s)) :
    IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s) := by
  let A := d.curvatureClockField s
  let E := (algebraicClosure A ℂ⸨X⸩).restrictScalars ℂ
  have hle : A ≤ E := fun _ hm => mem_algebraicClosure_iff.mpr (algebraic_of_mem hm)
  suffices hx : taylorAt d.x s ∈ E from mem_algebraicClosure_iff.mp (sigma_mem hr hx)
  by_contra hx
  have hxt : Transcendental E (taylorAt d.x s) :=
    fun ha => hx (mem_algebraicClosure_iff.mpr
      (algebraic_descend (A := E) (fun _ hm => mem_algebraicClosure_iff.mp hm) ha))
  obtain ⟨hk, hy'⟩ := q2_motion hr hc hs h he hle
    (laurentD.closure_mem (curvatureClock_D_mem d s)) (mem_algebraicClosure_iff.mpr hy) hxt
  have hu : Transcendental (d.curvatureField s) (d.clockAt s) := by
    intro ha
    obtain ⟨a, ha, hn⟩ := nonconstant hc.1 ha
    exact hn (flat_iff_D_zero.mpr hk a ha)
  exact hx (mem_algebraicClosure_iff.mpr
    (algebraic_exchange hu (clock_of_Y hr hc hs hi hr2 hr4 h ha hy')))

end QS.ActiveClock
