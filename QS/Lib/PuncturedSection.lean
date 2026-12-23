module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Punctured neighbourhoods on a regular level (step C6.3)

A point of a regular level `g = 0` of an analytic function, in a space of
dimension at least three, has arbitrarily small neighbourhoods in the level
that stay connected when the point is removed.
-/

namespace QS.PuncturedSection

open Set Filter Topology Metric Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem punctured_ball (hd : 1 < finrank ℝ E) (x : E) {r : ℝ} :
    IsPreconnected (ball x r \ {x}) := by
  let f (z : ℝ × E) := x + z.1 • z.2
  have he : ball x r \ {x} = f '' (Ioo 0 r ×ˢ sphere (0 : E) 1) := by
    ext y
    constructor
    · rintro ⟨hy,hne⟩
      have hp := sub_ne_zero.mpr (show y ≠ x from hne)
      refine ⟨(‖y-x‖, ‖y-x‖⁻¹ • (y-x)), ⟨⟨norm_pos_iff.mpr hp, ?_⟩, ?_⟩, ?_⟩
      · rw [← dist_eq_norm]
        exact mem_ball.mp hy
      · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
      · simp only [f,smul_inv_smul₀ (norm_ne_zero_iff.mpr hp),add_sub_cancel]
    · rintro ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
      have hz' : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz
      have he : dist (f (t,z)) x = t := by
        rw [dist_eq_norm]
        simp only [f,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1.le,hz',mul_one]
      exact ⟨mem_ball.mpr (he.trans_lt ht.2),dist_pos.mp (ht.1.trans_eq he.symm)⟩
  rw [he]
  have hc := isConnected_sphere (one_lt_rank_of_one_lt_finrank hd) (0 : E) zero_le_one
  exact (isPreconnected_Ioo.prod hc.2).image f (by unfold f; fun_prop)

/-- Near a point where `dg ≠ 0`, the level `g = 0` has neighbourhoods of the
point that remain connected after removing it. -/
public theorem regular {S : Set E} {g : E → ℝ} {x : E} (hd : 2 < finrank ℝ E)
    (hx : x ∈ S) (he : ∀ᶠ y in 𝓝 x, y ∈ S ↔ g y = 0)
    (ha : AnalyticAt ℝ g x) (h : fderiv ℝ g x ≠ 0) :
    ∃ V ∈ 𝓝[S] x, V ⊆ S ∧ IsPreconnected (V \ {x}) := by
  let L := fderiv ℝ g x
  let K := LinearMap.ker L.toLinearMap
  have hK : 1 < finrank ℝ K := by
    have hu := L.toLinearMap.finrank_range_add_finrank_ker
    have hv := Submodule.finrank_le (LinearMap.range L.toLinearMap)
    rw [finrank_self] at hv
    unfold K
    omega
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! hz
    exact h (ContinuousLinearMap.ext hz)
  let w := (L v)⁻¹ • v
  have hw : L w = 1 := by simp [w,hv]
  let F : E → E := fun y => y + (g y - L y) • w
  have hf : AnalyticAt ℝ F x :=
    analyticAt_id.add ((ha.sub (L.analyticAt x)).smul analyticAt_const)
  let I := ContinuousLinearEquiv.refl ℝ E
  have hD : HasFDerivAt F (I : E →L[ℝ] E) x := by
    have d : HasFDerivAt g L x := ha.differentiableAt.hasFDerivAt
    convert (hasFDerivAt_id x).add ((d.sub L.hasFDerivAt).smul_const w) using 1
    · rfl
    · ext y
      simp [I]
  have hs : HasStrictFDerivAt F (I : E →L[ℝ] E) x :=
    hD.fderiv ▸ hf.hasStrictFDerivAt
  let e := hs.toOpenPartialHomeomorph F
  have hxs : x ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hxt := e.map_source hxs
  have hL (y) : L (e y) = g y := by
    change L (y + (g y - L y) • w) = g y
    rw [map_add,map_smul,hw,smul_eq_mul,mul_one,add_sub_cancel]
  let a : K := ⟨e x,(hL x).trans (he.self_of_nhds.mp hx)⟩
  have hN : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ (e.symm z ∈ S ↔ g (e.symm z) = 0) := by
    have he' : ∀ᶠ y in 𝓝 (e.symm (e x)), y ∈ S ↔ g y = 0 := by rwa [e.left_inv hxs]
    exact (e.open_target.eventually_mem hxt).and ((e.symm.continuousAt hxt).eventually he')
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hN
  let ψ := e.symm ∘ K.subtypeL
  have hm (z : K) (hz : z ∈ ball a r) :
      z.val ∈ e.target ∧ ψ z ∈ S ∧ e (ψ z) = z.val := by
    obtain ⟨ht,hh⟩ := hsub (show z.val ∈ ball (e x) r from hz)
    refine ⟨ht,hh.mpr ?_,e.right_inv ht⟩
    rw [← hL,e.right_inv ht]
    exact z.property
  have hc : ContinuousOn ψ (ball a r) := e.symm.continuousOn.comp K.subtypeL.continuous.continuousOn
    (fun z hz => (hm _ hz).1)
  refine ⟨ψ '' ball a r, ?_,image_subset_iff.mpr (fun z hz => (hm z hz).2.1), ?_⟩
  · have hn := (e.continuousAt hxs).eventually (ball_mem_nhds (e x) hr)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hxs),
      mem_nhdsWithin_of_mem_nhds hn,mem_nhdsWithin_of_mem_nhds he] with y hy hys hyd hy'
    exact ⟨⟨e y,(hL y).trans (hy'.mp hy)⟩,hyd,e.left_inv hys⟩
  · have eq : ψ '' ball a r \ {x} = ψ '' (ball a r \ {a}) := by
      ext y
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hne⟩
        refine ⟨z,⟨hz,fun heq => hne ?_⟩,rfl⟩
        rw [show z = a from heq]
        exact e.left_inv hxs
      · rintro ⟨z,⟨hz,hne⟩,rfl⟩
        refine ⟨⟨z,hz,rfl⟩,fun heq => hne (Subtype.ext ?_)⟩
        exact (hm z hz).2.2.symm.trans (congrArg e (show ψ z = x from heq))
    rw [eq]
    exact (punctured_ball hK a (r := r)).image ψ (hc.mono sdiff_subset)

end QS.PuncturedSection
