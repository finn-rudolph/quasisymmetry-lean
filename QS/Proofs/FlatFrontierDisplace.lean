module

public import QS.Statements.FlatFrontierEstimates
import QS.Proofs.FlatFrontierOrbit
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Thickening

/-! Displaced evaluation and vanishing of every jet in a linear slab class at the join. -/

public section

namespace QS.FlatFrontierLevel

open Set Filter Topology Metric FlatCollar
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem displaced (hC : d.ClosureRules) {G : E3 → E3}
    (hG : ∀ i : Fin 3, d.ScalarBound 1 (fun x => G x i - x i))
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V) (hs : d.ScalarBound 1 f) :
    d.ScalarBound 2 (fun x => f (G x) - f x) := by
  let g (x : E3) := (f x : ℂ)
  have hc : ContDiffOn ℝ ∞ g d.V := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hd := hC.displace {g} {G} (by rw [image_singleton]; exact hs)
    (fun i => by rw [image_singleton]; exact hG i)
  have hK := compact_slab hv hv.width.le le_rfl
  have hV := hv.frontier.band.label.isOpen
  obtain ⟨r, hr, hW⟩ := hK.exists_cthickening_subset_open hV (slab_sub hv le_rfl)
  have hsub := thickening_subset_cthickening r (d.slab d.ε)
  have ho : IsOpen (thickening r (d.slab d.ε)) := isOpen_thickening
  specialize hd ⟨_, ho, self_subset_thickening hr _, ?_, ?_⟩
  · rintro _ rfl
    exact hc.mono (hsub.trans hW)
  · intro j
    have hc' : ContinuousOn (iteratedFDeriv ℝ j g) (cthickening r (d.slab d.ε)) := by
      intro x hx
      exact ((hc.contDiffAt (hV.mem_nhds (hW hx))).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    obtain ⟨C, hC'⟩ := hK.cthickening.exists_bound_of_continuousOn hc'
    refine ⟨C, ?_⟩
    rintro _ rfl x hx
    exact hC' x (hsub hx)
  simpa only [ScalarBound, image2_singleton, g, Complex.ofReal_sub] using hd

/-- The order `j` jet on the join vanishes, even for an arbitrary member of the family. -/
theorem bound_zero {S : Set Signal} (hs : d.Bound 1 S) {g : Signal} (hg : g ∈ S)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ strip 0) (j : ℕ) :
    ‖iteratedFDeriv ℝ j g y‖ = 0 := by
  obtain ⟨C, hC, η, hη, h⟩ := hs.2 j (1/2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D, -, hD⟩ := d.departure_flat_of_valid hv 1
  let f (t : ℝ) := C * (D * t ^ 1) ^ ((1 : ℝ) - 1 / 2)
  have hf : Continuous f := continuous_const.mul
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)).comp
      (continuous_const.mul (continuous_id.pow 1)))
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hz : f 0 = 0 := by simp only [f, pow_one, mul_zero, Real.zero_rpow (by norm_num : (1 : ℝ) - 1/2 ≠ 0)]
    simpa only [hz] using (hf.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_) (norm_nonneg _)
  filter_upwards [Ioc_mem_nhdsGT hη.1] with t ht'
  have htε : t ∈ Ioc 0 d.ε := ⟨ht'.1, ht'.2.trans hη.2⟩
  have hy' : y ∈ strip t := ⟨⟨hy.1.1, hy.1.2.trans ht'.1.le⟩, trivial⟩
  exact (h t ht' _ hg _ hy' j le_rfl).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (d.F_nonneg_of_valid hv t htε) (hD t htε) (by norm_num)) hC.le)

end QS.FlatFrontierLevel
