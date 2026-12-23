module

public import QS.Proofs.FlatFrontierFixedProjection
import QS.Proofs.FlatFrontierEstimatesPhysical
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierJets
import QS.Proofs.FlatFrontierLevel
import QS.Proofs.FlatFrontierPhaseSource
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The pulled sources. On the open part of the collar the same Fourier
differentiation rule as for the physical fields applies to a pulled field. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FrontierStrip FlatCollar Meridian Meridian.Fixed
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {g : Scalar} {δ : ℝ} {P : Budget} {n : ℤ}

def inside (d : FlatCollar) (ε : ℝ) := d.χ '' (Ioo 0 ε ×ˢ (univ : Set (ℝ × ℝ)))

theorem inside_sub (d : FlatCollar) (ε : ℝ) : inside d ε ⊆ d.slab ε :=
  image_mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))

include hv

theorem regular_inside (hle : ε ≤ d.ε) : d.frame.Regular (inside d ε) := by
  have hs := (inside_sub d ε).trans (hv.regular_slab hle)
  have hr := hv.regular
  refine ⟨?_, hr.unit, ?_, hr.invariant, hr.smooth.mono hs,fun _ h => hr.profile _ (hs h),
    fun _ h => hr.axis _ (hs h),fun _ h => hr.submersion _ (hs h)⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u,hu,rfl⟩
    have hu' : u ∈ d.box := ⟨box_of hv hle (Ioo_subset_Icc_self hu.1),trivial⟩
    have hc := (hv.chart u hu').1
    obtain ⟨e,he⟩ := d.chart_equiv hv hu'
    have hd : HasFDerivAt d.χ (e : (ℝ × ℝ × ℝ) →L[ℝ] E3) u := by
      rw [he]; exact (hc.differentiableAt (by simp)).hasFDerivAt
    rw [← (hc.hasStrictFDerivAt hd (by simp)).map_nhds_eq_of_equiv]
    exact image_mem_map ((isOpen_Ioo.prod isOpen_univ).mem_nhds hu)
  · rintro _ ⟨⟨ψ,m,φ⟩,hu,rfl⟩ t
    have h := box_of hv hle (Ioo_subset_Icc_self hu.1)
    refine ⟨(ψ,m,t+φ), ⟨hu.1,trivial⟩, ?_⟩
    change _ = rotatePoint d.o d.e t _
    rw [hv.rotation ψ h m φ,hv.rotation ψ h m (t+φ),
      rotatePoint_add hv.frontier.unit d.o t φ]

theorem period_of_mode (hle : ε ≤ d.ε) (g : Scalar) (n : ℤ)
    (hs : ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ (d.fieldMode g n) y) :
    SmoothPeriod ε d.L (d.fieldMode g n) := by
  refine ⟨hs,fun y hy => ?_⟩
  rw [base_coeff hv (box_of hv hle (by simpa using hy)), base_coeff hv (box_of hv hle hy),
    (base_period hv hle).step _ hy]

include hG

theorem pulled_period (hg : ContDiffOn ℝ ∞ g d.V) (n : ℤ) :
    SmoothPeriod ε d.L (d.fieldMode (g ∘ G) n) :=
  period_of_mode hv hG.le_width _ _ (fun _ hy => hG.mode_smooth hv hg n hy)

theorem pulled_smooth (hg : ContDiffOn ℝ ∞ g d.V) : ContDiffOn ℝ ∞ (g ∘ G) (inside d ε) := by
  intro x hx
  have hs := inside_sub _ _ hx
  exact ((hg.contDiffAt (hv.frontier.band.label.isOpen.mem_nhds (hG.maps _ hs))).comp x
    (hG.smoothAt hs)).contDiffWithinAt

theorem pulled_error (hp : Pays d δ P) (hn : n ≠ 0) (hg : ContDiffOn ℝ ∞ g d.V)
    (he : d.ScalarBound 2 (fun x => g (G x) - g x)) :
    Error P (d.fieldMode (g ∘ G) n - d.fieldMode g n) := by
  refine (hp.physical hn hv he).replace ?_
  filter_upwards [Ioo_mem_nhdsGT hG.width] with ψ hψ
  intro m
  have hy := box_of hv hG.le_width (Ioo_subset_Icc_self hψ)
  have hx : d.base (ψ,m) ∈ inside d ε := ⟨(ψ,m,0),⟨hψ,trivial⟩,rfl⟩
  have hr := regular_inside hv hG.le_width
  have hg' := hg.mono (show inside d ε ⊆ d.V from
    fun _ h => hv.sub ((hv.regular_slab hG.le_width (inside_sub _ _ h)).1))
  rw [Pi.sub_apply,base_coeff hv hy,base_coeff hv hy,base_coeff hv hy,sub_eq_iff_eq_add]
  have h := coeff_add (n := n) (M := 1) hr hx ((pulled_smooth hv hG hg).sub hg') hg'
  simpa only [Function.comp_def,sub_add_cancel] using h

theorem actual (hp : Pays d δ P) (hn : n ≠ 0) (hg : ContDiffOn ℝ ∞ g d.V)
    (he : d.ScalarBound 2 (fun x => g (G x) - g x)) {U : Field → Prop}
    (hu : Accepts ε d.L P U) (ha : U (d.fieldMode (g ∘ G) n)) : U (d.fieldMode g n) := by
  have hr := field_period hv hG.le_width (hg.mono (fun _ h => hv.sub h.1)) n
  have ht := hu.error ((hu.reg ha).sub hr) (pulled_error hv hG hp hn hg he)
  simpa only [sub_sub_cancel] using hu.sub ha ht

end QS.FlatFixed
