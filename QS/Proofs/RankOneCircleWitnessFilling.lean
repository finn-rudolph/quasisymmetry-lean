module

public import QS.Proofs.RankOneCircleWitnessScale
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Push forward a whole angular filling by the signed dilation.
The label and magnetic time are unchanged. In each chart the Boozer
coefficients pick up factors 4 and −8, and the waveform doubles. -/

public section

namespace QS.RankOneCircleWitness

variable {W G V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

theorem equilibrium (h : IsEquilibrium W B p) :
    IsEquilibrium (dilate '' W) (push B) (scaled 4 p) where
  isOpen := dilate.isOpenMap W h.isOpen
  field_smooth := smooth_push h.field_smooth
  pressure_smooth := smooth_scaled _ h.pressure_smooth
  nonzero := by
    rintro _ ⟨x, hx, rfl⟩
    rw [push_apply]
    exact smul_ne_zero (by norm_num) (h.nonzero x hx)
  solenoidal := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [divergence, partialDeriv, fderiv_push] using h.solenoidal x hx
  balance := by
    rintro _ ⟨x, hx, rfl⟩
    have hc : curl (push B) (dilate x) = curl B x := by
      simp only [curl, partialDeriv, fderiv_push]
    rw [hc, push_apply, cross_smul_right, h.balance x hx, gradient_scaled,
      ContinuousLinearEquiv.symm_apply_apply]
    congr 1
    norm_num

theorem axis (h : IsMagneticAxis W G B) :
    IsMagneticAxis (dilate '' W) (dilate '' G) (push B) := by
  obtain ⟨hsub, γ, L, hγ, hr, hd⟩ := h
  have he : ∀ t, deriv (dilate ∘ γ) t = dilate (deriv γ t) :=
    fun _ => deriv_const_smul_field (-2 : ℝ) γ
  refine ⟨Set.image_mono hsub, dilate ∘ γ, L, ?_, by rw [Set.range_comp, hr], ?_⟩
  · exact {
      period_pos := hγ.period_pos
      periodic := fun t => congrArg dilate (hγ.periodic t)
      contDiff := dilate.contDiff.comp hγ.contDiff
      injOn := fun _ hx _ hy heq => hγ.injOn hx hy (dilate.injective heq)
      deriv_ne_zero := fun t => by
        rw [he, dilate_apply]
        exact smul_ne_zero (by norm_num) (hγ.deriv_ne_zero t) }
  · intro t
    rw [he, hd, Function.comp_apply, push_apply, dilate_apply]

theorem solid (h : IsOpenSolidTorus W) : IsOpenSolidTorus (dilate '' W) := by
  obtain ⟨F, hF, hr, hd, hf⟩ := h
  refine ⟨dilate ∘ F, dilate.contDiff.comp_contDiffOn hF, by rw [Set.image_comp, hr],
    fun u hu => ?_, fun u hu v hv => ?_⟩
  · rw [dilate.comp_fderiv]
    exact dilate.bijective.comp (hd u hu)
  · exact dilate.injective.eq_iff.trans (hf u hu v hv)

theorem leaf_eq (V : Set E3) (s : E3 → ℝ) (t : ℝ) :
    leaf (dilate '' V) (s ∘ dilate.symm) t = dilate '' leaf V s t := by
  ext y
  simp only [leaf, dilate.image_eq_preimage_symm, Set.mem_ofPred_eq, Set.mem_preimage,
    Function.comp_apply]

theorem inside_eq (W G : Set E3) (s : E3 → ℝ) (t : ℝ) :
    inside (dilate '' W) (dilate '' G) (s ∘ dilate.symm) t = dilate '' inside W G s t := by
  ext y
  simp only [inside, dilate.image_eq_preimage_symm, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_sdiff, Set.mem_preimage, Function.comp_apply]

theorem label (h : IsRegularLabel V B p s I) :
    IsRegularLabel (dilate '' V) (push B) (scaled 4 p) (s ∘ dilate.symm) I where
  isOpen := dilate.isOpenMap V h.isOpen
  interval_open := h.interval_open
  interval_connected := h.interval_connected
  interval_nonempty := h.interval_nonempty
  image_eq := by
    rw [Set.image_image]
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h.image_eq
  smooth := smooth_pull h.smooth
  regular := by
    rintro _ ⟨x, hx, rfl⟩
    rw [gradient_pull]
    exact smul_ne_zero (by norm_num) (h.regular x hx)
  tangent := by
    rintro _ ⟨x, hx, rfl⟩
    rw [push_apply, gradient_pull, real_inner_smul_left, real_inner_smul_right, h.tangent x hx,
      mul_zero, mul_zero]
  compact := fun t ht => by
    rw [leaf_eq]
    exact (h.compact t ht).image dilate.continuous
  connected := fun t ht => by
    rw [leaf_eq]
    exact (h.connected t ht).image _ dilate.continuous.continuousOn
  pressure := fun t ht => by
    rw [leaf_eq]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [scaled_apply, scaled_apply, h.pressure t ht x hx y hy]

variable {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ}

theorem chart_deriv (X : ℝ × ℝ → E3) (u v : ℝ × ℝ) :
    fderiv ℝ (dilate ∘ X) u v = (-2 : ℝ) • fderiv ℝ X u v := by
  rw [dilate.comp_fderiv]
  rfl

theorem coefficients {v : ℝ × ℝ} {a c : ℝ} (h : HasBoozerCoefficients B s X v a c) :
    HasBoozerCoefficients (push B) (s ∘ dilate.symm) (dilate ∘ X) v (4 * a) (-8 * c) := by
  intro u
  obtain ⟨ha, hc⟩ := h u
  dsimp only [Function.comp_apply]
  rw [chart_deriv, gradient_pull, push_apply, real_inner_smul_left, real_inner_smul_right,
    ha, cross_smul_left, cross_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, ← hc]
  constructor
  · ring
  · norm_num [div_eq_mul_inv, mul_pow, mul_inv]
    ring

theorem representation (h : IsPrimitiveRepresentation V B s X M N b) :
    IsPrimitiveRepresentation (dilate '' V) (push B) (s ∘ dilate.symm)
      (dilate ∘ X) M N (fun t => 2 * b t) := by
  obtain ⟨hX, hpair, hper, ⟨u, v, huv⟩, hw⟩ := h
  refine ⟨?_, hpair, fun t => congrArg (fun a : ℝ => 2 * a) (hper t),
    ⟨u, v, fun he => huv (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he)⟩, fun t => ?_⟩
  · obtain ⟨a, a', c, c', ha, ha'⟩ := hX.coefficients
    exact {
      contDiff := dilate.contDiff.comp hX.contDiff
      range_eq := by rw [Set.range_comp, hX.range_eq]
      fibers := fun u v => dilate.injective.eq_iff.trans (hX.fibers u v)
      immersion := fun u => by
        rw [dilate.comp_fderiv]
        exact dilate.injective.comp (hX.immersion u)
      coefficients := ⟨_, _, _, _, coefficients ha, coefficients ha'⟩ }
  · rw [Function.comp_apply, push_apply, ← dilate_apply, norm_dilate, hw]

theorem filling (h : IsAngularFilling W G B p s I) :
    IsAngularFilling (dilate '' W) (dilate '' G) (push B) (scaled 4 p) (s ∘ dilate.symm) I where
  solid := solid h.solid
  equilibrium := equilibrium h.equilibrium
  axis := axis h.axis
  label := by
    rw [← Set.image_sdiff dilate.injective]
    exact label h.label
  enclosed := fun t ht => by
    rw [inside_eq]
    obtain ⟨hc, hi⟩ := h.enclosed t ht
    exact ⟨hc.image dilate.continuous,
      (Set.image_mono hi).trans (dilate.isOpenMap.image_interior_subset _)⟩
  shrinking := fun W' ho hs => by
    obtain ⟨t, ht, hi⟩ := h.shrinking (dilate ⁻¹' W') (ho.preimage dilate.continuous)
      (Set.image_subset_iff.mp hs)
    refine ⟨t, ht, ?_⟩
    rw [inside_eq]
    exact Set.image_subset_iff.mpr hi
  angular := fun t ht => by
    obtain ⟨X, M, N, b, hX⟩ := h.angular t ht
    rw [← Set.image_sdiff dilate.injective, leaf_eq]
    exact ⟨_, _, _, _, representation hX⟩

end QS.RankOneCircleWitness
