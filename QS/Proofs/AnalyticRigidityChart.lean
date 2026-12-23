module

public import QS.Proofs.AnalyticRigidityFlow
public import QS.Proofs.NestedRegion
import QS.Lib.LevelImmersion
import QS.Lib.PlanePeriods
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.Clopen

/-! # From a frame map to Boozer angles (steps A8 and A9)

A frame map is a local diffeomorphism onto the level, and two frame maps
that agree at one point agree after a translation of the plane. On a
connected compact level the images of the frame maps are open and pairwise
disjoint or equal, so one frame map covers the level (step A8). Its periods
form a discrete subgroup of the plane. Because the level is compact, the
periods span the plane. A linear change of the plane takes the period
lattice to `(2πℤ)²`, and the frame map becomes a joint chart (step A9).
-/

public section

namespace QS.Analytic

open Set Filter Topology JointBoozer
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {Y Z : ℝ × ℝ → E3}

/-- Evaluate the Boozer forms on a frame vector to recover its parameters. -/
theorem frame_coeff (hF : FrameHyp V B s) {x : E3} (hx : x ∈ V) (u : ℝ × ℝ) :
    inner ℝ (B x) (frameField B s u.1 u.2 x) = u.1 ∧
    inner ℝ (gradient s x) (cross (B x) (frameField B s u.1 u.2 x)) / ‖gradient s x‖ ^ 2 = u.2 := by
  refine ⟨inner_frameField (hF.nonzero x hx) _ _, ?_⟩
  rw [cross_frameField (hF.nonzero x hx) (hF.tangent x hx), inner_smul_right,
    real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2
      (norm_ne_zero_iff.mpr (hF.regular x hx)))]

/-- The derivative of a frame map is injective. -/
theorem IsFrameMap.immersion (hY : IsFrameMap (leaf V s t) B s Y) (hF : FrameHyp V B s)
    (u : ℝ × ℝ) : Function.Injective (fderiv ℝ Y u) := by
  intro v w h
  rw [hY.deriv, hY.deriv] at h
  have hv := frame_coeff hF (hY.mem u).1 v
  have hw := frame_coeff hF (hY.mem u).1 w
  rw [h] at hv
  exact Prod.ext (hv.1.symm.trans hw.1) (hv.2.symm.trans hw.2)

/-- A frame map is locally injective and maps neighbourhoods to relative
neighbourhoods in the level. -/
theorem IsFrameMap.local_chart (hY : IsFrameMap (leaf V s t) B s Y) (hF : FrameHyp V B s)
    (u : ℝ × ℝ) : (∃ U ∈ 𝓝 u, InjOn Y U) ∧
      ∀ U ∈ 𝓝 u, Y '' U ∈ 𝓝[leaf V s t] (Y u) := by
  have hs := hF.contDiffAt_label (hY.mem u).1
  refine level_immersion (s := s) (t := t)
    (hY.smooth.contDiffAt.hasStrictFDerivAt
      (hY.smooth.differentiable one_ne_zero u).hasFDerivAt one_ne_zero)
    (hs.hasStrictFDerivAt (hs.differentiableAt (by simp)).hasFDerivAt (by simp))
    (hY.immersion hF u) (label_surj (hF.regular _ (hY.mem u).1)) ?_ (by simp)
    (fun v => (hY.mem v).2) (fun _ hx => hx.2)
  intro v
  rw [hY.deriv]
  have h := inner_gradient_frameField (hF.tangent _ (hY.mem u).1) v.1 v.2
  rwa [gradient, InnerProductSpace.toDual_symm_apply] at h

private theorem translate (hY : IsFrameMap (leaf V s t) B s Y) (a : ℝ × ℝ) :
    IsFrameMap (leaf V s t) B s (fun u => Y (u + a)) := by
  refine ⟨hY.smooth.comp (contDiff_id.add contDiff_const), fun _ => hY.mem _, ?_⟩
  intro u v
  have hd := (hY.smooth.differentiable one_ne_zero _).hasFDerivAt.comp u
    ((hasFDerivAt_id (𝕜 := ℝ) u).add_const a)
  exact (congrArg (fun L : (ℝ × ℝ) →L[ℝ] E3 => L v) hd.fderiv).trans (hY.deriv _ _)

/-- Two frame maps that meet agree after translating their parameters. -/
theorem IsFrameMap.translate_eq (hY : IsFrameMap (leaf V s t) B s Y)
    (hZ : IsFrameMap (leaf V s t) B s Z) (hF : FrameHyp V B s) (hc : IsCompact (leaf V s t))
    {a b : ℝ × ℝ} (he : Y a = Z b) (u : ℝ × ℝ) : Y (u + a) = Z (u + b) := by
  have ha := translate hY a
  have hb := translate hZ b
  exact congrFun (eq_of_frame hF (leaf_subset _ _ _) hc id
    (ha.smooth.differentiable one_ne_zero) (hb.smooth.differentiable one_ne_zero)
    ha.deriv hb.deriv ha.mem hb.mem (by simpa using he)) u

/-- Step A8. On a connected compact level every frame map is onto, provided
a frame map exists through each point. -/
theorem range_frameMap (hF : FrameHyp V B s) (hc : IsCompact (leaf V s t))
    (hconn : IsConnected (leaf V s t))
    (hex : ∀ x ∈ leaf V s t, ∃ Z, IsFrameMap (leaf V s t) B s Z ∧ Z 0 = x)
    (hY : IsFrameMap (leaf V s t) B s Y) : range Y = leaf V s t := by
  have hloc : ∀ x ∈ leaf V s t, ∀ᶠ y in 𝓝[leaf V s t] x, x ∈ range Y ↔ y ∈ range Y := by
    intro x hx
    obtain ⟨Z, hZ, rfl⟩ := hex x hx
    filter_upwards [(hZ.local_chart hF 0).2 univ univ_mem] with y hy
    obtain ⟨u, -, rfl⟩ := hy
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨u + v, by simpa using hY.translate_eq hZ hF hc hv u⟩
    · rintro ⟨v, hv⟩
      exact ⟨-u + v, by simpa using hY.translate_eq hZ hF hc hv (-u)⟩
  refine Subset.antisymm (range_subset_iff.mpr hY.mem) fun y hy => ?_
  exact (hconn.isPreconnected.induction₂ (fun x z => x ∈ range Y ↔ z ∈ range Y) hloc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (hY.mem 0) hy).mp (mem_range_self 0)

/-- After a linear change of the plane, two parameters have the same image
exactly when they differ by a point of `(2πℤ)²`. Local injectivity makes the
period group discrete, and compactness makes it span the plane. -/
private theorem periods (hF : FrameHyp V B s) (hc : IsCompact (leaf V s t))
    (hY : IsFrameMap (leaf V s t) B s Y) (hr : range Y = leaf V s t) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ u v,
      Y (A u) = Y (A v) ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2 := by
  let L : Submodule ℤ (ℝ × ℝ) := {
    carrier := {u | Function.Periodic Y u}
    zero_mem' := fun x => by simp
    add_mem' := fun ha hb => Function.Periodic.add_period ha hb
    smul_mem' := fun n _ hu => Function.Periodic.zsmul hu n }
  have hf (u v) : Y u = Y v ↔ u - v ∈ L := by
    constructor
    · intro he w
      simpa only [sub_add_cancel, show w - v + u = w + (u - v) by abel] using
        hY.translate_eq hY hF hc he (w - v)
    · intro h
      simpa using (show Function.Periodic Y (u - v) from h) v
  obtain ⟨U, hU, hi⟩ := (hY.local_chart hF 0).1
  let _ : DiscreteTopology L := by
    apply discreteTopology_of_isOpen_singleton_zero
    apply isOpen_iff_mem_nhds.mpr
    rintro z (rfl : z = 0)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 ((0 : L) : ℝ × ℝ) from hU)] with y hy
    apply Subtype.ext
    apply hi hy (mem_of_mem_nhds hU)
    exact (hf _ 0).mpr (by simp)
  have hs := span_periods hc hr (fun u => (hY.local_chart hF u).2) L (fun u v => (hf u v).mp)
  obtain ⟨A, hA⟩ := normalize_periods L hs (τ := 2 * Real.pi) (by positivity)
  exact ⟨A, fun u v => by rw [hf, ← map_sub, hA]; rfl⟩

/-- Step A9. A frame map onto a compact level becomes a joint chart after a
linear change of the plane: the level has Boozer angles. -/
theorem exists_jointChart (hF : FrameHyp V B s) (hc : IsCompact (leaf V s t))
    (hY : IsFrameMap (leaf V s t) B s Y) (hr : range Y = leaf V s t) :
    ∃ X, IsJointChart (leaf V s t) B s X := by
  obtain ⟨A, hA⟩ := periods hF hc hY hr
  have hd (u v) : fderiv ℝ (Y ∘ A) u v = fderiv ℝ Y (A u) (A v) := by
    rw [fderiv_comp u (hY.smooth.differentiable one_ne_zero _) A.differentiableAt,
      A.hasFDerivAt.fderiv]
    rfl
  have hcoeff (v) : HasBoozerCoefficients B s (Y ∘ A) v (A v).1 (A v).2 := by
    intro u
    dsimp only [Function.comp_apply]
    rw [hd, hY.deriv]
    exact frame_coeff hF (hY.mem _).1 _
  refine ⟨Y ∘ A, hY.smooth.comp A.contDiff, ?_, hA, ?_, _, _, _, _, hcoeff (1, 0), hcoeff (0, 1)⟩
  · rw [range_comp, A.surjective.range_eq, image_univ, hr]
  · intro u v w h
    rw [hd, hd] at h
    exact A.injective (hY.immersion hF _ h)

end QS.Analytic
