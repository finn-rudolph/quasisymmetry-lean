module

public import QS.Proofs.CoreBinormalBarrier
public import QS.Proofs.CoreVariationKit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact

/-! Uniform comparison on any compact subset of a small neighborhood.
If the derivative in direction Z is O(M), one loses o(M) in passing to a
point where the same derivative of the defining function h vanishes. -/

public section
namespace QS.CoreBinormal
open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x : E3} {W Γ S : Set E3} {Z : E3 → E3} {h b g A : E3 → ℝ} {η M : ℝ}

/-- A positive transverse speed on a compact core dominates a continuous weight
after multiplication by a sufficiently large constant. -/
theorem speed_bound (hc : IsCompact Γ) (ha : ∀ x ∈ Γ, ContinuousAt A x)
    (hb : ∀ x ∈ Γ, ContinuousAt b x) (hp : ∀ x ∈ Γ, 0 < b x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝ˢ Γ, A y < C * b y := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (f := fun y => A y / b y) (fun x hx => ((ha x hx).div (hb x hx) (hp x hx).ne').continuousWithinAt)
  let K := |C| + 1
  refine ⟨K, by unfold K; positivity, eventually_nhdsSet_iff_forall.mpr fun x hx => ?_⟩
  have hlt : A x < K * b x := by
    rw [← div_lt_iff₀ (hp x hx)]
    calc A x / b x ≤ ‖A x / b x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ C := hC x hx
      _ < K := lt_add_of_le_of_pos (le_abs_self C) zero_lt_one
  exact (ha x hx).eventually_lt (continuousAt_const.mul (hb x hx)) hlt

/-- Local data for a single comparison. -/
@[expose] def AdmitsBarrier (Z : E3 → E3) (h b A : E3 → ℝ) (η C : ℝ) (y : E3) : Prop :=
  DifferentiableAt ℝ h y ∧ DifferentiableAt ℝ b y ∧
    ContinuousAt (fun z => fderiv ℝ h z (Z z)) y ∧
    A y < C * fderiv ℝ b y (Z y) ∧ |C * b y| ≤ η / 2

theorem admits_barrier (hc : IsCompact Γ) (hW : IsOpen W) (hΓ : Γ ⊆ W)
    (hh : ContDiffOn ℝ ∞ h W) (hb : ContDiffOn ℝ ∞ b W)
    (hz : ContinuousOn Z W) (ha : ContinuousOn A W)
    (hb0 : ∀ x ∈ Γ, b x = 0) (hp : ∀ x ∈ Γ, 0 < fderiv ℝ b x (Z x)) (hη : 0 < η) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝ˢ Γ, AdmitsBarrier Z h b A η C y := by
  have hdc {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f W) :
      ContinuousOn (fun y => fderiv ℝ f y (Z y)) W :=
    (hf.fderiv_of_isOpen hW (m := ∞) (by simp)).continuousOn.clm_apply hz
  obtain ⟨C, -, hC⟩ := speed_bound hc (fun x hx => ha.continuousAt (hW.mem_nhds (hΓ hx)))
    (fun x hx => (hdc hb).continuousAt (hW.mem_nhds (hΓ hx))) hp
  have hs : ∀ᶠ y in 𝓝ˢ Γ, |C * b y| ≤ η / 2 := by
    refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    have hcx := (continuousAt_const (y := C)).mul (hb.continuousOn.continuousAt (hW.mem_nhds (hΓ hx)))
    have hl : |C * b x| < η / 2 := by rw [hb0 x hx, mul_zero, abs_zero]; exact half_pos hη
    exact (hcx.abs.eventually (gt_mem_nhds hl)).mono fun _ hy => le_of_lt hy
  refine ⟨C, ?_⟩
  filter_upwards [hC, hs, hW.mem_nhdsSet.mpr hΓ] with y hy hy' hyW
  exact ⟨differentiableAt_of_contDiffOn hW hh hyW, differentiableAt_of_contDiffOn hW hb hyW,
    (hdc hh).continuousAt (hW.mem_nhds hyW), hy, hy'⟩

theorem compare_zero {C : ℝ} (hs : IsCompact S) (hc : CanDescend S h Z) (hM : 0 < M)
    (hd : ∀ y ∈ S, AdmitsBarrier Z h b A η C y)
    (hg : ∀ y ∈ S, DifferentiableAt ℝ g y)
    (hbd : ∀ y ∈ S, |fderiv ℝ g y (Z y)| ≤ A y * M) (hx : x ∈ S) :
    ∃ y ∈ S, fderiv ℝ h y (Z y) = 0 ∧ |g x| ≤ |g y| + η * M := by
  have hb (y) (hy : y ∈ S) : DifferentiableAt ℝ (fun z => M * (C * b z)) y :=
    (((hd y hy).2.1).const_mul _).const_mul _
  have hlt (y) (hy : y ∈ S) :
      |fderiv ℝ g y (Z y)| < fderiv ℝ (fun z => M * (C * b z)) y (Z y) := by
    rw [fderiv_const_mul ((hd y hy).2.1.const_mul _), fderiv_const_mul (hd y hy).2.1,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm M]
    exact (hbd y hy).trans_lt (mul_lt_mul_of_pos_right (hd y hy).2.2.2.1 hM)
  have hδ (y) (hy : y ∈ S) : |M * (C * b y)| ≤ M * (η / 2) := by
    rw [abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left (hd y hy).2.2.2.2 hM.le
  obtain ⟨y, hy, h0, hle⟩ := barrier hs hc (fun z hz => (hd z hz).2.2.1)
    (fun z hz => (hd z hz).1) hg hb hlt hδ hx
  exact ⟨y, hy, h0, by linarith⟩

@[expose] noncomputable def weight (Z : E3 → E3) (y : E3) : ℝ := ∑ i : Fin 3, |Z y i|

theorem weight_continuous (hz : ContDiffOn ℝ ∞ Z W) : ContinuousOn (weight Z) W :=
  continuousOn_finsetSum _ fun i _ => (contDiffOn_comp hz i).continuousOn.abs

theorem weight_bound (Z : E3 → E3) (h : ∀ i, |pd i g x| ≤ M) :
    |fderiv ℝ g x (Z x)| ≤ weight Z x * M := by
  rw [fderiv_eq_sum_pd, weight, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

end QS.CoreBinormal
