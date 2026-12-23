module

public import QS.Lib.ActiveClockFieldDependence
public import QS.Lib.ActiveClockFieldSignedActual
public import QS.Lib.ActiveClockFieldReality
public import QS.Lib.ActiveClockFieldTorsionLeading
import Mathlib.Algebra.CharP.IntermediateField

/-! Large-torsion argument at the formal center. -/

public section

namespace QS.ActiveClock.Torsion

open Pressure LaurentSeries IntermediateField LogOrder

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

theorem projection (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (hi : HasIncrementsOn d J) (hr2 : 2 ≤ r) (hr4 : r ≤ 4)
    (h : TaylorRowsThrough d s r) (ha : d.ActiveThroughAt s r) (he : PilotEquations d s) :
    IsAlgebraic (d.curvatureClockField s) (taylorAt d.Yc s) := by
  by_contra ht
  have hcoeff := coeffs_mem hr hc hs
  have hy := dependence hr hs h he (curvature_le d s (k_mem d s)) (curvatureClock_D_mem d s)
    (hcoeff 19 (by decide)) (hcoeff 20 (by decide))
  obtain ⟨o, p, ho⟩ := actual_pole hr hc hs h he hy ht
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  have hi' : (HahnSeries.C Complex.I : ℂ⸨X⸩) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  obtain ⟨j, hj, hu, hv⟩ := (p.plane p.leading).signed hi'
  have hsigned := signed_actual hr hc hs h hy ht p ho hj hu hv
  obtain ⟨h₁, h₂, hk⟩ := resonant_end hr hs h hj hsigned
  have hy' := dependence hr hs h he (k_mem d s) (curvature_D_mem d s)
    (by rw [h₁]; exact zero_mem _) (by rw [h₂]; exact zero_mem _)
  exact ht (constant_end hr hc hs hi hr2 hr4 h ha hy' hk)

end QS.ActiveClock.Torsion
