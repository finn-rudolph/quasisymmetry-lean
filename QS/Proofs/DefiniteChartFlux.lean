module

public import QS.Proofs.DefiniteChartProfile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integration of a positive radial density and division of a smooth one-sided
profile vanishing at zero. Smoothness of both quotients follows by integrating
on the Cartesian disk and applying the radial profile lemma. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open Set BoozerDisk
open scoped ContDiff Topology

noncomputable section

def flux (H : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, H v
def ratio (H : ℝ → ℝ) (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, H (t * u)

variable {H : ℝ → ℝ} {r u : ℝ}

theorem segment {a b : ℝ} (ha : a ∈ Ico 0 r) (hb : b ∈ Ico 0 r) :
    uIcc a b ⊆ Ico 0 r := (ordConnected_Ico).uIcc_subset ha hb

theorem smooth_ratio (hH : ContDiffOn ℝ ∞ H (Ico 0 r)) :
    ContDiffOn ℝ ∞ (ratio H) (Ico 0 r) := by
  have hm : MapsTo (fun p : (ℝ × ℝ) × ℝ => p.2 * ψ p.1)
      (disc r ×ˢ uIcc 0 1) (Ico 0 r) := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    have hu := mem_flux hz
    exact ⟨mul_nonneg ht.1 hu.1, (mul_le_of_le_one_left hu.1 ht.2).trans_lt hu.2⟩
  have hk : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun z t => H (t * ψ z)) (disc r ×ˢ uIcc 0 1) :=
    hH.comp (contDiffOn_snd.mul (smooth_psi.comp_contDiffOn contDiffOn_fst)) hm
  have hc : ContDiffOn ℝ ∞ (fun z => ratio H (ψ z)) (disc r) :=
    hk.parametric_intervalIntegral (open_disc r)
  apply (smooth_profile hc (fun z _ w _ e => by rw [e])).congr
  intro t ht
  simp only [profile, psi_sqrt ht.1]

theorem flux_ratio (H : ℝ → ℝ) (u : ℝ) : flux H u = u * ratio H u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [flux]
  unfold flux ratio
  rw [intervalIntegral.integral_comp_mul_right H hu]
  simp [hu]

theorem flux_deriv (hH : ContDiffOn ℝ ∞ H (Ico 0 r)) (hu : u ∈ Ioo 0 r) :
    HasDerivAt (flux H) (H u) u := by
  have hc := hH.continuousOn.mono (Ioo_subset_Ico_self (a := 0) (b := r))
  have h0 : (0 : ℝ) ∈ Ico 0 r := ⟨le_rfl, hu.1.trans hu.2⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (hH.continuousOn.mono (segment h0 (Ioo_subset_Ico_self hu))).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo u hu) (hc.continuousAt (isOpen_Ioo.mem_nhds hu))

theorem flux_mono (hH : ContDiffOn ℝ ∞ H (Ico 0 r)) (hp : ∀ t ∈ Ico 0 r, 0 < H t) :
    StrictMonoOn (flux H) (Ico 0 r) := by
  intro a ha b hb hab
  have h0 : (0 : ℝ) ∈ Ico 0 r := ⟨le_rfl, ha.1.trans_lt ha.2⟩
  have hsub : Icc a b ⊆ Ico 0 r := fun t ht => ⟨ha.1.trans ht.1, ht.2.trans_lt hb.2⟩
  have hpos := intervalIntegral.integral_pos hab (hH.continuousOn.mono hsub)
    (fun t ht => (hp t (hsub (Ioc_subset_Icc_self ht))).le)
    ⟨a, ⟨le_rfl, hab.le⟩, hp a ha⟩
  unfold flux
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hH.continuousOn.mono (segment h0 ha)).intervalIntegrable
    (hH.continuousOn.mono (segment ha hb)).intervalIntegrable]
  exact lt_add_of_pos_right _ hpos

theorem ratio_pos (hH : ContDiffOn ℝ ∞ H (Ico 0 r)) (hp : ∀ t ∈ Ico 0 r, 0 < H t)
    (hu : u ∈ Ico 0 r) : 0 < ratio H u := by
  rcases hu.1.eq_or_lt with he | h
  · subst u
    simpa [ratio] using hp 0 hu
  have hlt := flux_mono hH hp ⟨le_rfl, h.trans hu.2⟩ hu h
  rw [flux_ratio, zero_mul, flux_ratio] at hlt
  exact pos_of_mul_pos_right hlt h.le

theorem smooth_division (hH : ContDiffOn ℝ ∞ H (Ico 0 r)) (h0 : H 0 = 0) :
    ∃ J : ℝ → ℝ, ContDiffOn ℝ ∞ J (Ico 0 r) ∧ ∀ u ∈ Ico 0 r, H u = u * J u := by
  let D := derivWithin H (Ico 0 r)
  have hd : ContDiffOn ℝ ∞ D (Ico 0 r) := hH.derivWithin (uniqueDiffOn_Ico 0 r) (by simp)
  refine ⟨ratio D, smooth_ratio hd, fun u hu => ?_⟩
  have hsub : Icc 0 u ⊆ Ico 0 r := fun _ ht => ⟨ht.1, ht.2.trans_lt hu.2⟩
  have hder : ∀ x ∈ Ioo 0 u, HasDerivAt H (D x) x := by
    intro x hx
    have hm : Ico 0 r ∈ 𝓝 x := Ico_mem_nhds hx.1 (hx.2.trans hu.2)
    exact ((hH.differentiableOn (by simp) x (mem_of_mem_nhds hm)).hasDerivWithinAt).hasDerivAt hm
  rw [← flux_ratio, flux, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
    (hH.continuousOn.mono hsub) hder (hd.continuousOn.mono
      (segment ⟨le_rfl, hu.1.trans_lt hu.2⟩ hu)).intervalIntegrable, h0, sub_zero]

end

end QS.DefiniteDisk.Chart
