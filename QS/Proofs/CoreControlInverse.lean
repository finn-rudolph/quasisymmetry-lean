module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The inverse of an injective smooth map of an open set of `ℝ × ℝ` with bijective
derivative is smooth with bijective derivative on the image (`exists_smooth_inverse`), from
Mathlib's inverse function theorem and the uniqueness of local inverses. -/

public section

namespace QS.CoreControl

open scoped ContDiff Topology

/-- The left inverse `G` of `F` is smooth with bijective derivative at `F a`. -/
theorem inverse_at {F G : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ F x))
    (hGF : ∀ x ∈ S, G (F x) = x) {a : ℝ × ℝ} (ha : a ∈ S) :
    ContDiffAt ℝ ∞ G (F a) ∧ Function.Bijective (fderiv ℝ G (F a)) := by
  have hFa : ContDiffAt ℝ ∞ F a := hF.contDiffAt (hS.mem_nhds ha)
  set e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ F a).toLinearMap (hbij a ha)).toContinuousLinearEquiv
  have he : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ F a := by ext <;> rfl
  have hd : HasFDerivAt F (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) a := by
    rw [he]; exact (hFa.differentiableAt (by simp)).hasFDerivAt
  have hstrict := hFa.hasStrictFDerivAt hd (by simp)
  have hev : ∀ᶠ x in 𝓝 a, G (F x) = x := Filter.eventually_of_mem (hS.mem_nhds ha) hGF
  have hloc := hstrict.localInverse_unique hev
  have hcd : ContDiffAt ℝ ∞ G (F a) :=
    (hFa.to_localInverse hd (by simp)).congr_of_eventuallyEq hloc
  have hG' := hstrict.to_local_left_inverse hev
  refine ⟨hcd, ?_⟩
  rw [hG'.hasFDerivAt.fderiv]
  exact e.symm.bijective

/-- **Smooth inverse.** An injective smooth map of an open set `S` onto `T` with bijective
derivative has a smooth inverse on `T`, injective with bijective derivative, with image `S`. -/
theorem exists_smooth_inverse {F : ℝ × ℝ → ℝ × ℝ} {S T : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) (hinj : Set.InjOn F S) (himg : F '' S = T)
    (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ F x)) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ G T ∧ G '' T = S ∧ Set.InjOn G T ∧
      ∀ y ∈ T, Function.Bijective (fderiv ℝ G y) := by
  set G := Function.invFunOn F S
  have hGF : ∀ x ∈ S, G (F x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hT : ∀ y ∈ T, ∃ a ∈ S, F a = y := fun y hy => by
    rw [← himg] at hy; exact hy
  refine ⟨G, fun y hy => ?_, ?_, fun y hy y' hy' h => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hT y hy
    exact (inverse_at hS hF hbij hGF ha).1.contDiffWithinAt
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hT y hy
      rw [hGF a ha]; exact ha
    · intro hx
      exact ⟨F x, himg ▸ Set.mem_image_of_mem F hx, hGF x hx⟩
  · obtain ⟨a, ha, rfl⟩ := hT y hy
    obtain ⟨a', ha', rfl⟩ := hT y' hy'
    rw [hGF a ha, hGF a' ha'] at h
    rw [h]
  · obtain ⟨a, ha, rfl⟩ := hT y hy
    exact (inverse_at hS hF hbij hGF ha).2

end QS.CoreControl
