module

public import QS.Proofs.FlatFrontierSmall
import QS.Proofs.FlatFrontierOrbit
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import QS.Proofs.FlatFrontierEstimatesPhysical
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Measure physical derivatives by applying the inverse chart differential.
Directions and functions need only be regular at the points of the closed slab. -/

public section

namespace QS.FlatCollar

open Set Filter Topology FlatFrontierLevel
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem Valid.inv_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ strip (d.ε/2),
    ‖ContinuousLinearMap.inverse (fderiv ℝ d.χ y)‖ ≤ K := by
  obtain ⟨K,hK⟩ := periodic_bound hv.width hv.length
    (fun y hy => d.chartInv_smooth hv (d.mem_box_of_abs_lt hy))
    (fun y hy => by
      rw [d.fderiv_chart_periodic _ (fun z hz => d.chart_add_L hv (d.mem_box_of_abs_lt hz)) hy])
    (fun y hy => by rw [d.fderiv_chart_periodic _
      (fun z hz => d.chart_add_two_pi hv (d.mem_box_of_abs_lt hz)) hy]) 0
  refine ⟨max K 0,le_max_right _ _,fun y hy => ?_⟩
  have h := hK y hy
  rw [norm_iteratedFDeriv_zero] at h
  exact h.trans (le_max_left _ _)

variable {ε : ℝ} {f : E3 → ℝ} {v : E3 → E3}

theorem ScalarBound.small_deriv (hf : d.ScalarBound 1 f) (hε : 0 < ε)
    (hs : ∀ x ∈ d.slab ε, ContDiffAt ℝ ∞ f x) :
    d.Small 1 (fderiv ℝ f) := by
  intro b hb hb'
  obtain ⟨C,hC,η,hη,h⟩ := hf.2 1 (1-b) (by linarith) (by linarith) (by linarith)
  obtain ⟨K,hK,hKi⟩ := hv.inv_bound
  refine ⟨C*K,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hη.1,Ioc_mem_nhdsGT (half_pos hv.width),Ioc_mem_nhdsGT hε]
    with τ hτ ht he
  rintro _ ⟨y,hy,rfl⟩
  let g (z) := (f (d.χ z) : ℂ)
  have he' : ‖iteratedFDeriv ℝ 1 g y‖ ≤ C * d.F τ ^ (1-(1-b)) := h τ hτ _ rfl y hy 1 le_rfl
  rw [norm_iteratedFDeriv_one,sub_sub_cancel] at he'
  have hF := d.F_nonneg_of_valid hv τ ⟨hτ.1,hτ.2.trans hη.2⟩
  have hu := d.mem_box_of_strip hv (hτ.2.trans hη.2) hy
  have hd := (hs _ ⟨y,strip_mono' he.2 hy,rfl⟩).differentiableAt (by simp)
  have hχ := (hv.chart _ hu).1.differentiableAt (by simp)
  have hg : fderiv ℝ g y =
      Complex.ofRealCLM.comp ((fderiv ℝ f (d.χ y)).comp (fderiv ℝ d.χ y)) :=
    (Complex.ofRealCLM.hasFDerivAt.comp y (hd.hasFDerivAt.comp y hχ.hasFDerivAt)).fderiv
  obtain ⟨e,heq⟩ := d.chart_equiv hv hu
  let A := ContinuousLinearMap.inverse (fderiv ℝ d.χ y)
  have hA := hKi y (strip_mono' ht.2 hy)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hw : fderiv ℝ g y (A w) = ↑(fderiv ℝ f (d.χ y) w) := by
    unfold A
    rw [hg,← heq,ContinuousLinearMap.inverse_equiv]
    simp
  rw [← Complex.norm_real,← hw]
  calc
    _ ≤ ‖fderiv ℝ g y‖ * ‖A w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * d.F τ ^ b * (K * ‖w‖) :=
      mul_le_mul he' ((A.le_opNorm w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem ScalarBound.direction (hf : d.ScalarBound 1 f) (hε : 0 < ε) (hle : ε ≤ d.ε)
    (hs : ∀ x ∈ d.slab ε, ContDiffAt ℝ ∞ f x) (hc : ∀ x ∈ d.slab ε, ContinuousAt v x) :
    d.Small 1 (fun x => fderiv ℝ f x (v x)) := by
  refine (hf.small_deriv hv hε hs).scale hv hε hle hc fun x _ => ?_
  rw [mul_comm]
  exact ContinuousLinearMap.le_opNorm _ _

theorem VectorBound.direction {g : E3 → E3} (hg : d.VectorBound 1 g) (hε : 0 < ε) (hle : ε ≤ d.ε)
    (hs : ∀ x ∈ d.slab ε, ContDiffAt ℝ ∞ g x) (hc : ∀ x ∈ d.slab ε, ContinuousAt v x) :
    d.Small 1 (fun x => fderiv ℝ g x (v x)) := by
  refine small_vector hv fun i => ?_
  let L : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hi : ∀ x ∈ d.slab ε, ContDiffAt ℝ ∞ (fun z => g z i) x :=
    fun x hx => L.contDiff.contDiffAt.comp x (hs _ hx)
  refine ((hg i).direction hv hε hle hi hc).congr hε fun x hx => ?_
  have he : fderiv ℝ (fun z => g z i) x =
      L.comp (fderiv ℝ g x) :=
    (L.hasFDerivAt.comp x ((hs x hx).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [he]
  rfl

variable {G : E3 → E3} (hG : d.IsLevelMap ε G)
include hG

omit hv in
theorem IsLevelMap.smoothAt {x : E3} (hx : x ∈ d.slab ε) : ContDiffAt ℝ ∞ G x := by
  obtain ⟨U,hu,hsub,hs⟩ := hG.smooth
  exact hs.contDiffAt (hu.mem_nhds (hsub hx))

theorem IsLevelMap.shift_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E3 → E} (hs : ContDiffOn ℝ ∞ g d.V) : d.Small 1 (fun x => g (G x) - g x) := by
  have hc := compact_slab hv hG.width.le hG.le_width
  have hi := hc.image_of_continuousOn (f := G) fun x hx => (hG.smoothAt hx).continuousAt.continuousWithinAt
  have hv' : d.slab ε ∪ G '' d.slab ε ⊆ d.V := union_subset (slab_sub hv hG.le_width)
    (image_subset_iff.mpr (fun x hx => hG.maps x hx))
  obtain ⟨L,hL⟩ := compact_lipschitz (hc.union hi)
    (fun x hx => hs.contDiffAt (hv.frontier.band.label.isOpen.mem_nhds (hv' hx)))
  have hΔ : d.VectorBound 1 (fun x => G x - x) := hG.near
  refine (hΔ.small hv).compare hG.width L.2 fun x hx => ?_
  rw [← dist_eq_norm,← dist_eq_norm]
  exact hL.dist_le_mul _ (Or.inr (mem_image_of_mem G hx)) _ (Or.inl hx)

end QS.FlatCollar
