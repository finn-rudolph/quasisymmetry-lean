module

public import QS.Lib.ActiveClockFieldOverX
public import QS.Lib.ActiveClockFieldProjective
import Mathlib.Algebra.CharP.IntermediateField

/-! The projective system on the Laurent field of the formal germ. -/

public section

namespace QS.ActiveClock.Torsion

open Pressure LaurentSeries IntermediateField MomentField LogOrder

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

theorem P_mem (hr : d.RegularOn J) (hs : s ∈ J)
    {A : IntermediateField ℂ ℂ⸨X⸩} (hk : taylorAt d.k s ∈ A)
    (hd : ∀ a ∈ A, derivative ℂ a ∈ A) (n : ℕ) :
    laurentD.intDeriv^[n] (P (jetVars d s)) ∈ A := by
  induction n with
  | zero =>
    change taylorAt d.pD s - taylorAt d.x s ∈ A
    rw [pD_eq hr hs, add_sub_cancel_right]
    exact A.div_mem (hd _ hk) hk
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hd _ ih

theorem coeffs_mem (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J) :
    ∀ i ∈ coeffs, jetVars d s i ∈ d.curvatureClockField s := by
  have le : d.clockField s ≤ d.curvatureClockField s :=
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin ℂ _ (Set.mem_insert _ _)))
  have h₁ := modes_mem hr hc hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  have h₂ := modes_mem hr hc hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
  intro i hi
  simp only [coeffs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact curvature_le d s (k_mem d s)
  · rw [jet_k_inv hr hs]; exact inv_mem (curvature_le d s (k_mem d s))
  · exact jet_const _ _ _ _ (by decide)
  · exact jet_const _ _ _ _ (by decide)
  · exact le h₁.1
  · exact le h₁.2
  · exact le h₂.1
  · exact le h₂.2
  · exact jet_const _ _ _ _ (by omega)

theorem actual_pole (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (he : PilotEquations d s)
    (hy : IsAlgebraic (over (d.curvatureClockField s) (taylorAt d.x s)) (taylorAt d.Yc s))
    (ht : Transcendental (d.curvatureClockField s) (taylorAt d.Yc s)) :
    ∃ o, AtY (jetVars d s) laurentD.intDeriv o ∧
      DifferentialPole (realBase (d.curvatureClockField s)) (taylorAt d.Yc s) o (derivative ℂ) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  let A := d.curvatureClockField s
  let y := taylorAt d.Yc s
  have hk := curvature_le d s (k_mem d s)
  have hd := curvatureClock_D_mem d s
  have hx := exchange ht hy
  have hdy := projected_D hr hs h hk hd hy ht
  obtain ⟨o, p⟩ := realBase_pole hd ht
  have hy' : IsAlgebraic (over A y) y := algebraic_of_mem mem_over
  have hu : IsAlgebraic (Extension (realBase A) y) (U (jetVars d s)) := by
    rw [← realBase_over]
    exact hy'.inv.mul hx
  have hv : IsAlgebraic (Extension (realBase A) y) (V (jetVars d s)) := by
    rw [← realBase_over, V, ← show derivative ℂ y = jetVars d s 13 from (jet_model hr hs h).d_T0]
    exact (hy'.inv.pow 2).mul hdy
  have hh : H (jetVars d s) * y = 1 := inv_mul_cancel₀ p.ne
  have hv' : H (jetVars d s) ^ 2 * derivative ℂ y = V (jetVars d s) := by
    rw [V, ← show derivative ℂ y = jetVars d s 13 from (jet_model hr hs h).d_T0]
  refine ⟨o, ⟨jet_model hr hs h, reduced hr hs h he, p.order, ?_,
    fun i hi => p.base _ (coeffs_mem hr hc hs i hi),
    fun n => p.base _ (P_mem hr hs hk hd n), p.ne, p.pole,
    p.estimate hh hv' hu, p.estimate hh hv' hv⟩, p⟩
  intro q
  rw [← map_ratCast (algebraMap ℝ ℂ⸨X⸩)]
  exact p.base _ ((realBase A).algebraMap_mem _)

end QS.ActiveClock.Torsion
