module

public import QS.Proofs.ZeroJoinFixedChart
import Mathlib.Analysis.Calculus.MeanValue

/-! Bounded comparison length in each meridional chart. Compactness then
isolates the limiting values of the three modes with vanishing T derivative.
This need not identify, orient or parametrize any global closed curve. -/

@[expose] public section

namespace QS.Meridian.Fixed

variable {k : Branch}

open Set Filter Topology Metric Chart
open scoped ContDiff

variable {b : Scale k}

theorem local_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E3} (hx : x ∈ interior b.C) :
    ∃ N ∈ 𝓝 x, IsOpen N ∧ ∀ ε, ∀ y ∈ N, ∀ z ∈ N, y ∈ b.D ε →
      b.f.ψ z = b.f.ψ y → b.f.E z = b.f.E y →
      ∀ (g : E3 → E), ContDiffOn ℝ ∞ g b.U →
      ∀ L ≥ 0, (∀ w ∈ b.D ε, ‖dir b.f.T g w‖ ≤ L) → ‖g z - g y‖ ≤ 4 * L := by
  have hu := b.data.slabs.inside (interior_subset hx)
  obtain ⟨Y,W,hv,hw,hY,hinv⟩ := inverse b.reg b.data.slabs.inside hx
  have hcont := (smooth b.reg x).continuousOn.continuousAt (b.reg.isOpen.mem_nhds hu)
  obtain ⟨N,hN,hopen,hxN⟩ := _root_.mem_nhds_iff.mp ((eventually_mem_set.mpr
    (ball_mem_nhds x (show (0:ℝ) < 1 by norm_num))).and
    (hY.and (hcont.eventually (eventually_mem_set.mpr hw))))
  refine ⟨N,hopen.mem_nhds hxN,hopen,?_⟩
  intro ε y hy z hz hε hψ hE g hg L hL hB
  obtain ⟨hy₁,hy₂,hy₃⟩ := hN hy
  obtain ⟨hz₁,hz₂,hz₃⟩ := hN hz
  let a := inner ℝ (z - y) (b.f.T x)
  have ha : |a| ≤ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.reg.norm_T hu, mul_one, ← dist_eq_norm]
    exact (dist_triangle_right z y x).trans (by linarith [mem_ball.mp hz₁,mem_ball.mp hy₁])
  let w := fun t : ℝ => G b.f x y + t • (G b.f x z - G b.f x y)
  have hmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w t ∈ W := by
    apply hv.segment_subset hy₃ hz₃
    rw [segment_eq_image']
    exact ⟨t,ht,rfl⟩
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ d, HasDerivAt (fun t => g (Y (w t))) d t ∧ ‖d‖ ≤ 4*L := by
    obtain ⟨hc,hgY,hdY,u,hu',hdir⟩ := hinv (w t) (hmem t ht)
    have hflux : b.f.ψ (Y (w t)) = b.f.ψ y := by
      rw [← flux b.reg hu (Y (w t)), hgY]
      simp only [w, map_add, map_sub, map_smul, flux b.reg hu, hψ, sub_self, smul_zero, add_zero]
    have hD : Y (w t) ∈ b.D ε := by
      rw [b.slab]
      exact ⟨hc, by rw [hflux]; exact Scale.height_mem hε⟩
    have hw' : HasDerivAt w (a • b.f.T x) t := by
      rw [show a • b.f.T x = _ from (diff_eq x hE hψ).symm]
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const
        (G b.f x z - G b.f x y)).const_add (G b.f x y)
    have hh := (b.reg.diff hg (b.sub ε hD)).hasFDerivAt.comp_hasDerivAt t
      (hdY.hasFDerivAt.comp_hasDerivAt t hw')
    refine ⟨_,hh,?_⟩
    rw [map_smul, hdir, map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact (mul_le_mul ha (mul_le_mul hu' (hB _ hD) (norm_nonneg _) (by norm_num))
      (by positivity) (by norm_num)).trans (by linarith)
  choose! d hd' using hd
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hd' t ht).1.hasDerivWithinAt)
    (fun t ht => (hd' t (Ico_subset_Icc_self ht)).2)
  simpa only [w, zero_smul, add_zero, one_smul, add_sub_cancel, hy₂, hz₂] using he

end QS.Meridian.Fixed
