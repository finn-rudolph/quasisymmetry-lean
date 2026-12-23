module

public import QS.Defs.RegularBand
public import QS.Defs.RotationMatch
import QS.Proofs.ResonantBandFlow
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.IntermediateValue

/-! One rotation field on the whole band over an interval, for `ResonantAzimuthal`. Two rotation
fields that agree near a point are equal, being affine. If the generator is locally a rotation
field near every point of the band over `D`, the points where it agrees locally with a fixed
one and those where it agrees with another one are disjoint open sets. Each leaf is connected,
so it lies in one of them, and the label is an open map since `∇s ≠ 0`; the interval `D` is
connected, so all leaves lie in the first set. Connectedness of the band is not needed. -/

public section

namespace QS.ResonantBand

open Filter Topology Set
open scoped ContDiff

/-- Two rotation fields that agree near one point agree everywhere. -/
theorem rotationField_eq_of_eventuallyEq {o e o' e' x : E3}
    (h : rotationField o e =ᶠ[𝓝 x] rotationField o' e') :
    rotationField o e = rotationField o' e' := by
  have hd := h.fderiv_eq (𝕜 := ℝ)
  rw [(hasFDerivAt_rotationField o e x).fderiv, (hasFDerivAt_rotationField o' e' x).fderiv] at hd
  have hw : ∀ w : E3, cross e w = cross e' w := fun w => by
    rw [← crossCLM_apply, ← crossCLM_apply, hd]
  have hee : e = e' := by
    have h0 := hw (EuclideanSpace.single 0 1)
    have h1 := hw (EuclideanSpace.single 1 1)
    have c01 := congrArg (fun v : E3 => v 1) h0
    have c02 := congrArg (fun v : E3 => v 2) h0
    have c12 := congrArg (fun v : E3 => v 2) h1
    simp [cross_coord1, cross_coord2] at c01 c02 c12
    exact eq_of_coords c12 c02 c01
  subst hee
  have hx := h.self_of_nhds
  funext z
  have hz : z - o = (z - x) + (x - o) := by abel
  have hz' : z - o' = (z - x) + (x - o') := by abel
  simp only [rotationField] at hx ⊢
  rw [hz, hz', cross_add_right', cross_add_right', hx]

/-- A submersion to the line maps neighbourhoods to neighbourhoods. -/
theorem image_mem_nhds_of_gradient_ne_zero {V : Set E3} {s : E3 → ℝ} (hV : IsOpen V)
    (hs : ContDiffOn ℝ ∞ s V) {x : E3} (hx : x ∈ V) (hreg : gradient s x ≠ 0)
    {W : Set E3} (hW : W ∈ 𝓝 x) : s '' W ∈ 𝓝 (s x) := by
  have hstrict : HasStrictFDerivAt s (fderiv ℝ s x) x :=
    (hs.contDiffAt (hV.mem_nhds hx)).hasStrictFDerivAt_fderiv (by simp)
  have hne : fderiv ℝ s x ≠ 0 := by
    intro h0
    apply hreg
    simp [gradient, h0]
  have hsurj : (fderiv ℝ s x).range = ⊤ := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ s x v ≠ 0 := by
      by_contra! hcon
      exact hne (ContinuousLinearMap.ext hcon)
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨(r / fderiv ℝ s x v) • v, ?_⟩
    simp [div_mul_cancel₀ r hv]
  rw [← hstrict.map_nhds_eq_of_surj hsurj]
  exact image_mem_map hW

/-- Gluing: local agreement with rotation fields near every point of the band over `D` gives one
rotation field on all of it. -/
theorem exists_rotationField_of_local {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I D : Set ℝ}
    {K : E3 → E3} (hlab : IsRegularLabel V B p s I) (hD : IsBandInterval I D)
    (hloc : ∀ x ∈ V, s x ∈ D → ∃ o e : E3, K =ᶠ[𝓝 x] rotationField o e) :
    ∃ o e : E3, ∀ x ∈ V, s x ∈ D → K x = rotationField o e x := by
  obtain ⟨hDI, hDopen, hDconn, t₀, ht₀⟩ := hD
  obtain ⟨x₀, hx₀, hsx₀⟩ : t₀ ∈ s '' V := hlab.image_eq ▸ hDI ht₀
  obtain ⟨o, e, h₀⟩ := hloc x₀ hx₀ (hsx₀ ▸ ht₀)
  refine ⟨o, e, ?_⟩
  set R := rotationField o e with hR
  have hVD : IsOpen {y | y ∈ V ∧ s y ∈ D} :=
    hlab.smooth.continuousOn.isOpen_inter_preimage hlab.isOpen hDopen
  set W := {y | (y ∈ V ∧ s y ∈ D) ∧ K =ᶠ[𝓝 y] R} with hW
  set W' := {y | (y ∈ V ∧ s y ∈ D) ∧ ∃ o' e' : E3, K =ᶠ[𝓝 y] rotationField o' e' ∧
    rotationField o' e' ≠ R} with hW'
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, hyK⟩
    filter_upwards [hVD.mem_nhds hy, hyK.eventuallyEq_nhds] with z hz hzK
    exact ⟨hz, hzK⟩
  have hW'o : IsOpen W' := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, o', e', hyK, hne⟩
    filter_upwards [hVD.mem_nhds hy, hyK.eventuallyEq_nhds] with z hz hzK
    exact ⟨hz, o', e', hzK, hne⟩
  have hdisj : Disjoint W W' := by
    rw [Set.disjoint_left]
    rintro y ⟨-, hyK⟩ ⟨-, o', e', hyK', hne⟩
    exact hne (rotationField_eq_of_eventuallyEq (hyK.symm.trans hyK')).symm
  have hcover : ∀ y ∈ V, s y ∈ D → y ∈ W ∪ W' := by
    intro y hy hyD
    obtain ⟨o', e', hyK⟩ := hloc y hy hyD
    by_cases hR' : rotationField o' e' = R
    · exact Or.inl ⟨⟨hy, hyD⟩, hR' ▸ hyK⟩
    · exact Or.inr ⟨⟨hy, hyD⟩, o', e', hyK, hR'⟩
  -- each leaf over `D` lies on one side
  have hleaf : ∀ t ∈ D, leaf V s t ⊆ W ∪ W' := by
    rintro t ht y ⟨hy, rfl⟩
    exact hcover y hy ht
  have hpre : ∀ t ∈ D, IsPreconnected (leaf V s t) :=
    fun t ht => (hlab.connected t (hDI ht)).isPreconnected
  -- images of the two sides are disjoint open sets covering `D`
  have himg_open : ∀ U : Set E3, IsOpen U → U ⊆ V → IsOpen (s '' U) := by
    intro U hU hUV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    exact image_mem_nhds_of_gradient_ne_zero hlab.isOpen hlab.smooth (hUV hy)
      (hlab.regular y (hUV hy)) (hU.mem_nhds hy)
  have hU : IsOpen (s '' W) := himg_open W hWo fun y hy => hy.1.1
  have hU' : IsOpen (s '' W') := himg_open W' hW'o fun y hy => hy.1.1
  have hUdisj : Disjoint (s '' W) (s '' W') := by
    rw [Set.disjoint_left]
    rintro t ⟨y, hy, rfl⟩ ⟨z, hz, hzt⟩
    have hyl : y ∈ leaf V s (s y) := ⟨hy.1.1, rfl⟩
    have hzl : z ∈ leaf V s (s y) := ⟨hz.1.1, hzt⟩
    have hsub := (hpre (s y) hy.1.2).subset_left_of_subset_union hWo hW'o hdisj
      (hleaf (s y) hy.1.2) ⟨y, hyl, hy⟩
    exact Set.disjoint_left.mp hdisj (hsub hzl) hz
  have hDcover : D ⊆ s '' W ∪ s '' W' := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ : t ∈ s '' V := hlab.image_eq ▸ hDI ht
    rcases hcover y hy ht with h | h
    · exact Or.inl ⟨y, h, rfl⟩
    · exact Or.inr ⟨y, h, rfl⟩
  have hDW : D ⊆ s '' W := hDconn.isPreconnected.subset_left_of_subset_union hU hU' hUdisj
    hDcover ⟨t₀, ht₀, x₀, ⟨⟨hx₀, hsx₀ ▸ ht₀⟩, h₀⟩, hsx₀⟩
  intro x hx hxD
  obtain ⟨y, hy, hyx⟩ := hDW hxD
  have hsub := (hpre (s x) hxD).subset_left_of_subset_union hWo hW'o hdisj
    (hleaf (s x) hxD) ⟨y, ⟨hy.1.1, hyx⟩, hy⟩
  exact (hsub ⟨hx, rfl⟩).2.self_of_nhds

end QS.ResonantBand
