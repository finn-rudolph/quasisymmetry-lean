module

public import QS.Lib.ActiveClockFieldTilt
public import QS.Lib.ActiveClockFieldLogEstimate
import QS.Lib.MomentFieldValuationPole
import Mathlib.Algebra.CharP.IntermediateField

/-! Consequences of dependence of x,Y over a differential base.
Riccati closes the algebraic extension. In particular when the base
is the curvature field and k is constant, terminal recovery together
with exchange already excludes transcendental Y. -/

@[expose] public section

namespace QS.ActiveClock.Torsion

open Pressure LaurentSeries IntermediateField MomentField LogOrder

noncomputable section

def over (A : IntermediateField ℂ ℂ⸨X⸩) (x : ℂ⸨X⸩) :=
  adjoin ℂ (insert x (A : Set ℂ⸨X⸩))

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}
  {A : IntermediateField ℂ ℂ⸨X⸩} {x y : ℂ⸨X⸩}

theorem le_over : A ≤ over A x := (Set.subset_insert _ _).trans (subset_adjoin ℂ _)

theorem mem_over : x ∈ over A x := subset_adjoin ℂ _ (Set.mem_insert _ _)

theorem exchange (hy : Transcendental A y) (h : IsAlgebraic (over A x) y) :
    IsAlgebraic (over A y) x :=
  algebraic_exchange (S := (A : Set ℂ⸨X⸩)) (by rwa [adjoin_self]) h

theorem closed_over_x (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (hk : taylorAt d.k s ∈ A) (hd : ∀ a ∈ A, derivative ℂ a ∈ A)
    (hy : IsAlgebraic (over A (taylorAt d.x s)) (taylorAt d.Yc s)) :
    ∀ a ∈ algebraicClosure (over A (taylorAt d.x s)) ℂ⸨X⸩,
      derivative ℂ a ∈ algebraicClosure (over A (taylorAt d.x s)) ℂ⸨X⸩ := by
  let B := over A (taylorAt d.x s)
  let E := (algebraicClosure B ℂ⸨X⸩).restrictScalars ℂ
  have hle : B ≤ E := fun _ h' => mem_algebraicClosure_iff.mpr (algebraic_of_mem h')
  have hk' : taylorAt d.k s ∈ E := hle (le_over hk)
  have hx : taylorAt d.x s ∈ E := hle mem_over
  apply D_algebraic_adjoin laurentD D_const
  rintro _ (rfl | h')
  · rw [D_x hr hs h]
    exact E.add_mem (E.add_mem (pow_mem hx _) (E.mul_mem (pow_mem (C_mem E _) _)
      (E.sub_mem E.one_mem (E.inv_mem (pow_mem hk' _)))))
      (E.div_mem (E.mul_mem (E.mul_mem (ofNat_mem E 2) (C_mem E _))
        (mem_algebraicClosure_iff.mpr hy)) (pow_mem hk' _))
  · exact hle (le_over (hd _ h'))

theorem constant_end (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (hi : HasIncrementsOn d J) (hr2 : 2 ≤ r) (hr4 : r ≤ 4) (h : TaylorRowsThrough d s r)
    (ha : d.ActiveThroughAt s r)
    (hy : IsAlgebraic (over (d.curvatureField s) (taylorAt d.x s)) (taylorAt d.Yc s))
    (hk : derivative ℂ (taylorAt d.k s) = 0) :
    IsAlgebraic (d.curvatureClockField s) (taylorAt d.Yc s) := by
  have hu : IsAlgebraic (over (d.curvatureField s) (taylorAt d.x s)) (d.clockAt s) :=
    clock_of_state hr hc hs hi h hr2 hr4 ha
      (closed_over_x hr hs h (k_mem d s) (curvature_D_mem d s) hy)
      (le_over (k_mem d s)) (algebraic_of_mem (sigma_mem hr mem_over))
  have ht : Transcendental (d.curvatureField s) (d.clockAt s) := by
    intro hn
    obtain ⟨a, ha, ha'⟩ := nonconstant hc.1 hn
    exact ha' (flat_iff_D_zero.mpr hk _ ha)
  have hx := exchange ht hu
  have he : over (d.curvatureField s) (d.clockAt s) = d.curvatureClockField s := by
    unfold over PressureData.curvatureField PressureData.curvatureClockField
    rw [adjoin_insert_adjoin]
  rw [he] at hx
  apply algebraic_descend _ hy
  apply algebraic_adjoin_le
  rintro _ (rfl | ht')
  · exact hx
  · exact algebraic_of_mem (he ▸ le_over ht')

def realBase (A : IntermediateField ℂ ℂ⸨X⸩) : IntermediateField ℝ ℂ⸨X⸩ :=
  A.toSubfield.toIntermediateField fun c => by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    exact C_mem A _

theorem realBase_over (A : IntermediateField ℂ ℂ⸨X⸩) (x : ℂ⸨X⸩) :
    realBase (over A x) = Extension (realBase A) x := by
  apply le_antisymm
  · have hle : realBase A ≤ Extension (realBase A) x := LogOrder.base_le
    intro b hb
    change b ∈ adjoin ℂ (insert x (A : Set ℂ⸨X⸩)) at hb
    induction hb using IntermediateField.adjoin_induction with
    | mem c h =>
      rcases h with rfl | h
      · exact variable_mem
      · exact hle h
    | algebraMap b => exact hle (A.algebraMap_mem b)
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
    | inv _ _ h => exact inv_mem h
  · apply adjoin_le_iff.mpr
    rintro _ (rfl | h)
    · exact mem_over
    · exact (le_over h : _ ∈ over A x)

theorem realBase_pole (hd : ∀ a ∈ A, derivative ℂ a ∈ A)
    (hy : Transcendental A y) :
    ∃ o, DifferentialPole (realBase A) y o (derivative ℂ) := by
  obtain ⟨o, ho, hb, hp⟩ := exists_isOrder_pole hy
  have hn : y ≠ 0 := fun h => hy (algebraic_of_mem (h.symm ▸ A.zero_mem))
  refine ⟨o, ⟨ho, fun c hc hn => hb ⟨c,hc⟩ (fun h => hn (congrArg Subtype.val h)), hp, hn⟩,
    laurentD, hd, fun a _ b _ => laurentD.add a b, fun a _ b _ => laurentD.mul a b, ?_⟩
  intro c
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    TaylorField.derivative_C]

theorem projected_D (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (hk : taylorAt d.k s ∈ A) (hd : ∀ a ∈ A, derivative ℂ a ∈ A)
    (hy : IsAlgebraic (over A (taylorAt d.x s)) (taylorAt d.Yc s))
    (ht : Transcendental A (taylorAt d.Yc s)) :
    IsAlgebraic (over A (taylorAt d.Yc s)) (derivative ℂ (taylorAt d.Yc s)) := by
  have hh := closed_over_x hr hs h hk hd hy _ (mem_algebraicClosure_iff.mpr hy)
  apply algebraic_descend _ (mem_algebraicClosure_iff.mp hh)
  apply algebraic_adjoin_le
  rintro _ (rfl | h')
  · exact exchange ht hy
  · exact algebraic_of_mem (le_over h')

end

end QS.ActiveClock.Torsion
