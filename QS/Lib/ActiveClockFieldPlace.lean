module

public import QS.Lib.ActiveClockFieldRates
public import QS.Lib.MomentFieldOrder
import QS.Lib.MomentFieldPuiseuxBound
import QS.Lib.MomentFieldValuationPole
import Mathlib.Algebra.CharP.IntermediateField

/-!
# The clock place

Apply the valuation and Puiseux bounds to the entire relative algebraic closure of Fₖ(u)
in the Laurent field. Restrict the base to real scalars for those lemmas.
-/

public section

namespace QS.ActiveClock

open Pressure LaurentSeries IntermediateField MomentField

structure ClockPlace (d : PressureData) (s : ℝ) (o : ℂ⸨X⸩ → ℚ) : Prop where
  order : IsOrder o
  base : ∀ c ∈ d.curvatureField s, c ≠ 0 → o c = 0
  pole : o (d.clockAt s) = -1
  D : ∀ y, IsAlgebraic (d.curvatureClockField s) y → y ≠ 0 →
    OrdGe o (derivative ℂ y) (o y)

private theorem stable_root {K : Type*} [Field K] [Algebra ℝ K]
    {S : Set K} {D : K → K} {h : K} (hD : IsDerivative D)
    (hc : ∀ c : ℝ, D (algebraMap ℝ K c) = 0)
    (hs : ∀ y ∈ S, D y ∈ adjoin ℝ S) (ha : IsAlgebraic (adjoin ℝ S) h) :
    IsDerivOn (adjoin ℝ (insert h S)) D := by
  let A := adjoin ℝ S
  let E := adjoin ℝ (insert h S)
  have hle : A ≤ E := adjoin_le_iff.mpr ((Set.subset_insert _ _).trans (subset_adjoin ℝ _))
  have hm : ∀ c : ℝ, D (algebraMap ℝ K c) ∈ E := fun c => by rw [hc]; exact E.zero_mem
  have hd := hD.adjoin_mem hle hm (fun y hy => hle (hs y hy))
  refine ⟨hD.adjoin_mem le_rfl hm ?_, fun a _ b _ => hD.add a b, fun a _ b _ => hD.mul a b, hc⟩
  rintro _ (rfl | hy)
  · exact hD.algebraic_mem hle hd (subset_adjoin _ _ (Set.mem_insert _ _)) ha
  · exact hle (hs _ hy)

private theorem real_C (c : ℝ) : algebraMap ℝ ℂ⸨X⸩ c = HahnSeries.C (algebraMap ℝ ℂ c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private noncomputable def realBase (A : IntermediateField ℂ ℂ⸨X⸩) : IntermediateField ℝ ℂ⸨X⸩ :=
  A.toSubfield.toIntermediateField fun c => by rw [real_C]; exact C_mem A _

theorem exists_clock_place {d : PressureData} {s : ℝ}
    (hu : Transcendental (d.curvatureField s) (d.clockAt s)) :
    ∃ o, ClockPlace d s o := by
  obtain ⟨o, ho, hbase, hpole⟩ := exists_isOrder_pole hu
  let k := realBase (d.curvatureField s)
  let S := insert (d.clockAt s) (k : Set ℂ⸨X⸩)
  let A := adjoin ℝ S
  have hb : ∀ c ∈ k, c ≠ 0 → o c = 0 := fun c hc hn =>
    hbase ⟨c, hc⟩ (fun h => hn (congrArg Subtype.val h))
  refine ⟨o, ho, hb, hpole, ?_⟩
  intro y hy hn
  have hle : k ≤ A := (Set.subset_insert _ _).trans (subset_adjoin ℝ _)
  have hsub : realBase (d.curvatureClockField s) ≤ A := by
    intro a ha
    change a ∈ adjoin ℂ (insert (d.clockAt s) (Set.range (derivativeSeries d.k s))) at ha
    induction ha using IntermediateField.adjoin_induction with
    | mem b h =>
      rcases h with rfl | h
      · exact subset_adjoin ℝ _ (Set.mem_insert _ _)
      · exact hle (subset_adjoin ℂ _ h : b ∈ d.curvatureField s)
    | algebraMap b => exact hle ((d.curvatureField s).algebraMap_mem b)
    | add _ _ _ _ h₁ h₂ => exact A.add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact A.mul_mem h₁ h₂
    | inv _ _ h => exact A.inv_mem h
  have hy' : IsAlgebraic A y := algebraic_mono hsub hy
  have hc : ∀ c : ℝ, derivative ℂ (algebraMap ℝ ℂ⸨X⸩ c) = 0 := by
    intro c
    rw [real_C, ← algebraMap_C, D_const]
  have hs : ∀ b ∈ S, derivative ℂ b ∈ A := by
    rintro _ (rfl | h)
    · rw [clock_D]
      exact A.mul_mem (hle (C_mem (d.curvatureField s) _)) (subset_adjoin ℝ _ (Set.mem_insert _ _))
    · exact hle (curvature_D_mem d s _ h)
  let := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  exact ordGe_derivOn_of_isAlgebraic (k := k) hy' ho hb hpole (clock_ne_zero d s)
    (stable_root laurentD hc hs hy') (curvature_D_mem d s) (C_mem (d.curvatureField s) _)
    (clock_D d s) y (subset_adjoin ℝ _ (Set.mem_insert _ _)) hn

end QS.ActiveClock
