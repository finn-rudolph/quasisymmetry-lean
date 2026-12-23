module

public import QS.Lib.InvariantFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.LeftRightNhds

/-! # Forward invariance from a barrier (step C2.4)

Let `K` be a closed set whose boundary is locally a regular level `h = 0`
of a `C²` function, with `K = {h ≤ 0}` nearby. If the derivative of `h`
along a `C¹` field is nonpositive on the boundary, no solution leaves `K`.
Near a boundary point the distance to the level `h = 0` is at most a
constant times `h`, so the derivative of `h` along the field is at most
`C h` where `h ≥ 0`, and Gronwall's inequality applies.
-/

namespace QS.SmoothFlow

open Set Filter Topology Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : E → E} {U K : Set E} {h : E → ℝ} {x : E}

private theorem distance_bound (hs : ContDiffAt ℝ 2 h x) (hn : fderiv ℝ h x ≠ 0)
    (hx : h x = 0) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, 0 ≤ h y → ∃ z ∈ N, h z = 0 ∧ dist y z ≤ C * h y := by
  let L := fderiv ℝ h x
  have he : ∃ v, L v ≠ 0 := by
    by_contra! h0
    exact hn (ContinuousLinearMap.ext h0)
  obtain ⟨v,hv⟩ := he
  have hr : L.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨(a / L v) • v, ?_⟩
    change L _ = a
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  let R := L.nonlinearRightInverseOfSurjective hr
  have hp : 0 < R.nnNorm := L.nonlinearRightInverseOfSurjective_nnNorm_pos hr
  let c : ℝ≥0 := R.nnNorm⁻¹ / 2
  have hc : 0 < c := by unfold c; positivity
  let d : ℝ := (R.nnNorm : ℝ)⁻¹ - c
  have hd : 0 < d := by
    simp only [d,c,NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_inv]
    have hp' : 0 < (R.nnNorm : ℝ)⁻¹ := by positivity
    linarith
  obtain ⟨S,hS,ha⟩ := (hs.hasStrictFDerivAt_fderiv (by simp)).approximates_deriv_on_nhds
    (Or.inr hc)
  obtain ⟨r,hp',hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hN)
  have hc' : ContinuousAt (fun y => dist y x + h y / d) x :=
    (continuousAt_id.dist continuousAt_const).add (hs.continuousAt.div_const _)
  have hlt : dist x x + h x / d < r := by simpa [hx]
  refine ⟨d⁻¹, ?_⟩
  filter_upwards [hc'.eventually (gt_mem_nhds hlt)] with y hy
  intro hy'
  have sub : closedBall y (h y / d) ⊆ S ∩ N := by
    intro z hz
    apply hsub
    rw [mem_ball]
    exact lt_of_le_of_lt (dist_triangle z y x) (by
      change dist y x + h y / d < r at hy
      linarith [mem_closedBall.mp hz])
  obtain ⟨z,hz,h0⟩ := ha.surjOn_closedBall_of_nonlinearRightInverse R
    (div_nonneg hy' hd.le) (sub.trans inter_subset_left) (show (0 : ℝ) ∈ closedBall (h y) (d * (h y / d)) by
      rw [mem_closedBall, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hy']
      exact le_of_eq (mul_div_cancel₀ _ hd.ne').symm)
  exact ⟨z,(sub hz).2,h0,by rw [dist_comm, mul_comm, ← div_eq_mul_inv]; exact mem_closedBall.mp hz⟩

private theorem rate_bound (hw : ContDiffAt ℝ 1 W x) (hs : ContDiffAt ℝ 2 h x)
    (hn : fderiv ℝ h x ≠ 0) (hx : h x = 0)
    (hb : ∀ᶠ y in 𝓝 x, h y = 0 → fderiv ℝ h y (W y) ≤ 0) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, 0 ≤ h y → fderiv ℝ h y (W y) ≤ C * h y := by
  let f (z : E) := fderiv ℝ h z (W z)
  have hf : ContDiffAt ℝ 1 f x := (hs.fderiv_right (by norm_num)).clm_apply hw
  obtain ⟨A,S,hS,hl⟩ := hf.exists_lipschitzOnWith
  obtain ⟨C,hC⟩ := distance_bound hs hn hx (inter_mem hS hb)
  refine ⟨A * C, ?_⟩
  filter_upwards [hS,hC] with y hy hcy
  intro hy'
  obtain ⟨z,hz,h0,hd⟩ := hcy hy'
  have he := (hl.dist_le_mul y hy z hz.1).trans
    (mul_le_mul_of_nonneg_left hd A.coe_nonneg)
  rw [Real.dist_eq, ← mul_assoc] at he
  change f y ≤ _
  exact le_trans (sub_le_iff_le_add.mp ((le_abs_self _).trans he))
    (add_le_of_nonpos_right (hz.2 h0))

omit [FiniteDimensional ℝ E] in
private theorem no_exit {γ : ℝ → E} {a b T : ℝ} {C : ℝ}
    (hs : IsSolIcc W U T γ) (ha : 0 ≤ a) (hb : b ≤ T)
    (he : ∀ t ∈ Icc a b, DifferentiableAt ℝ h (γ t) ∧
      fderiv ℝ h (γ t) (W (γ t)) ≤ C * h (γ t)) (hz : h (γ a) ≤ 0) (hab : a ≤ b) :
    h (γ b) ≤ 0 := by
  have hd (t) (ht : t ∈ Icc a b) := (he t ht).1.hasFDerivAt.comp_hasDerivWithinAt t
    (hs t (Icc_subset_Icc ha hb ht)).1
  have hh := le_gronwallBound_of_liminf_deriv_right_le (f := h ∘ γ)
    (f' := fun t => fderiv ℝ h (γ t) (W (γ t))) (K := C) (ε := 0)
    (a := a) (b := b) (fun t ht => (hd t ht).continuousWithinAt.mono (Icc_subset_Icc ha hb))
    (fun t ht _ hr => ((hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc (ha.trans ht.1) hb))).liminf_right_slope_le hr)
    hz (fun t ht => by rw [add_zero]; exact (he _ (Ico_subset_Icc_self ht)).2)
    b (right_mem_Icc.mpr hab)
  simpa only [gronwallBound_ε0_δ0, Function.comp_apply] using hh

/-- Step C2.4. If the field points inward or is tangent along the regular
boundary of a closed set, every solution that starts in the set stays in
it. -/
public theorem traps_of_barrier (hw : ∀ x ∈ U, ContDiffAt ℝ 1 W x)
    (hc : IsClosed K) (hk : K ⊆ U)
    (hb : ∀ x ∈ frontier K, ∃ h : E → ℝ, ContDiffAt ℝ 2 h x ∧ fderiv ℝ h x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, (y ∈ K ↔ h y ≤ 0) ∧ (h y = 0 → fderiv ℝ h y (W y) ≤ 0)) :
    Traps W U K := by
  intro γ T h0 hγ t ht
  by_contra hn
  have hg : ContinuousOn γ (Icc 0 t) := fun r hr => (hγ.mono ht.2 r hr).1.continuousWithinAt
  have hclosed : IsClosed (Icc 0 t ∩ γ ⁻¹' K) := by
    apply isClosed_of_closure_subset
    intro r hr
    have hr' := closure_minimal inter_subset_left isClosed_Icc hr
    refine ⟨hr', ?_⟩
    exact hc.closure_eq ▸ (show γ r ∈ closure K from
      (show MapsTo γ (Icc 0 t ∩ γ ⁻¹' K) K from fun _ hz => hz.2).closure_of_continuousOn
        (hg.mono (closure_minimal inter_subset_left isClosed_Icc)) hr)
  obtain ⟨a,⟨ha,hk'⟩,hl⟩ := (isCompact_Icc.of_isClosed_subset hclosed
    inter_subset_left).exists_isGreatest ⟨0,left_mem_Icc.mpr ht.1,h0⟩
  have hat : a < t := ha.2.lt_of_ne (by rintro rfl; exact hn hk')
  have hout (r) (hr : r ∈ Ioc a t) : γ r ∉ K :=
    fun hr' => hr.1.not_ge (hl ⟨⟨ha.1.trans hr.1.le,hr.2⟩,hr'⟩)
  have hright : ContinuousWithinAt γ (Ici a) a :=
    (hg a ha).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hat) (Icc_subset_Icc ha.1 le_rfl))
  have noevent : ¬ ∀ᶠ r in 𝓝[≥] a, γ r ∈ K := by
    intro he
    obtain ⟨r,hr,hkr⟩ := Filter.nonempty_of_mem
      (inter_mem (Ioc_mem_nhdsGT hat) (nhdsWithin_mono a Ioi_subset_Ici_self he))
    exact hout _ hr hkr
  have hfr : γ a ∈ frontier K := ⟨subset_closure hk',fun hi =>
    noevent (hright.eventually (mem_interior_iff_mem_nhds.mp hi))⟩
  obtain ⟨h,hs,hd,he⟩ := hb _ hfr
  have hz : h (γ a) = 0 := by
    refine le_antisymm (he.self_of_nhds.1.mp hk') (le_of_not_gt fun hlt => ?_)
    apply noevent
    filter_upwards [hright.eventually he, hright.eventually (hs.continuousAt.eventually
      (gt_mem_nhds hlt))] with r hr hneg
    exact hr.1.mpr (le_of_lt hneg)
  obtain ⟨C,hC⟩ := rate_bound (hw _ (hk hk')) hs hd hz (he.mono fun _ hy => hy.2)
  have hn' := hright.eventually (he.and (hC.and
    (hs.eventually (by simp))))
  obtain ⟨b,hab,hsb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (inter_mem (Icc_mem_nhdsGE hat) hn')
  have hbt := (hsb (right_mem_Icc.mpr hab.le)).1.2
  apply hout b ⟨hab,hbt⟩
  apply (hsb (right_mem_Icc.mpr hab.le)).2.1.1.mpr
  apply no_exit (C := C) hγ ha.1 (hbt.trans ht.2) _ hz.le hab.le
  intro r hr
  obtain ⟨hrt,hrk,hrc,hrd⟩ := hsb hr
  refine ⟨hrd.differentiableAt (by simp), hrc ?_⟩
  rcases hr.1.eq_or_lt with rfl|hlt
  · exact hz.ge
  exact le_of_not_ge (fun hle => hout r ⟨hlt,hrt.2⟩ (hrk.1.mpr hle))

end QS.SmoothFlow
