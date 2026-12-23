module

public import QS.Defs.NestedEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import QS.Lib.CircleOrbit
import QS.Lib.LevelImmersion
public import QS.Proofs.AnalyticRigidityReduction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The cut of a section with a surface consists of circles (step C6.3)

Let a flux surface have Boozer angles, and let `g` be a function that is
constant along a fixed direction `k` of the angle plane, with level `g = 0`
transverse to the field on the surface. Then through each point of the cut
`{g = 0}` with the surface there is a circle, open in the cut: the image
of the line through the point in the direction `k`. This image is open in
the cut, because lines of direction `k` and field lines are local
coordinates on the surface. Being open for every starting point, it is
also closed, hence compact, and a compact orbit of the real line is a
circle.
-/

namespace QS.Analytic

open Set Filter Topology JointBoozer
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {s g : E3 → ℝ} {t : ℝ} {X : ℝ × ℝ → E3}
    {k : ℝ × ℝ}

private theorem chart_open (hf : FrameHyp V B s)
    (hX : IsJointChart (leaf V s t) B s X) (u : ℝ × ℝ) :
    ∀ A ∈ 𝓝 u, X '' A ∈ 𝓝[leaf V s t] (X u) := by
  have hs := hf.contDiffAt_label (chart_mem hX u).1
  refine (level_immersion (S := leaf V s t) (s := s) (t := t)
    (hX.contDiff.contDiffAt.hasStrictFDerivAt
      (chart_differentiable hX u).hasFDerivAt one_ne_zero)
    (hs.hasStrictFDerivAt (hs.differentiableAt (by simp)).hasFDerivAt (by simp))
    (hX.immersion u) (label_surj (hf.regular _ (chart_mem hX u).1)) ?_ (by simp)
    (fun v => (chart_mem hX v).2) (fun _ hx => hx.2)).2
  intro v
  have ht := chart_tangent hf hX u v
  rwa [gradient, InnerProductSpace.toDual_symm_apply] at ht

private noncomputable def line (u k : ℝ × ℝ) (r : ℝ) := u + r • k

private theorem along_line (hX : IsJointChart (leaf V s t) B s X)
    (hg : ContDiffOn ℝ 1 g V) (hf : FrameHyp V B s)
    (hd : ∀ u, fderiv ℝ g (X u) (fderiv ℝ X u k) = 0)
    (u : ℝ × ℝ) (r : ℝ) : g (X (line u k r)) = g (X u) := by
  have h (z : ℝ) : HasDerivAt ((g ∘ X) ∘ line u k) 0 z := by
    have d : HasDerivAt (line u k) k z := by
      simpa only [line, one_smul] using! ((hasDerivAt_id' z).smul_const k).const_add u
    have dg := (hg.contDiffAt (hf.isOpen.mem_nhds (chart_mem hX (line u k z)).1)).differentiableAt
      one_ne_zero
    have dd := (dg.comp _ (chart_differentiable hX _)).hasFDerivAt.comp_hasDerivAt z d
    rw [fderiv_comp _ dg (chart_differentiable hX _), ContinuousLinearMap.comp_apply,
      show fderiv ℝ g _ (fderiv ℝ X _ k) = 0 from hd (line u k z)] at dd
    exact dd
  simpa [line] using is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt)
    (fun z => (h z).deriv) r 0

private theorem orbit_open (hf : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    (hg : ContDiffOn ℝ 1 g V) (hk : k ≠ 0)
    (hd : ∀ u, fderiv ℝ g (X u) (fderiv ℝ X u k) = 0)
    (ht : ∀ x ∈ leaf V s t, g x = 0 → fderiv ℝ g x (B x) ≠ 0)
    (u : ℝ × ℝ) (hu : g (X u) = 0) (r : ℝ) (A : Set ℝ) (ha : A ∈ 𝓝 r) :
    (X ∘ line u k) '' A ∈ 𝓝[leaf (leaf V s t) g 0] (X (line u k r)) := by
  let v := line u k r
  let F := g ∘ X
  have hv := chart_mem hX v
  have d := hg.contDiffAt (hf.isOpen.mem_nhds hv.1)
  have he (z) : F (line u k z) = 0 := (along_line hX hg hf hd u z).trans hu
  have df : ContDiffAt ℝ 1 F v := d.comp v hX.contDiff.contDiffAt
  have dfe : fderiv ℝ F v = (fderiv ℝ g (X v)).comp (fderiv ℝ X v) :=
    fderiv_comp v (d.differentiableAt one_ne_zero) (chart_differentiable hX v)
  have sur : Function.Surjective (fderiv ℝ F v) := by
    obtain ⟨A, hA⟩ := chart_basis hf hX
    let w := A.symm (‖B (X v)‖ ^ 2, 0)
    have hw : fderiv ℝ X v w = B (X v) := by
      have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hf.nonzero _ hv.1))
      rw [hA]
      simp [w, frameField, ← mul_smul, hn]
    intro c
    refine ⟨(c / fderiv ℝ g (X v) (B (X v))) • w, ?_⟩
    rw [map_smul, dfe, ContinuousLinearMap.comp_apply, hw, smul_eq_mul,
      div_mul_cancel₀ _ (ht _ hv (he r))]
  have hl := ((hasStrictFDerivAt_id (𝕜 := ℝ) r).smul_const k).const_add u
  have rel : line u k '' A ∈ 𝓝[{z | F z = 0}] v := by
    refine (level_immersion (Y := line u k) (s := F) (t := 0) hl
      (df.hasStrictFDerivAt (df.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)
      ?_ sur ?_ (by simp) he (fun _ h => h)).2 _ ha
    · exact smul_left_injective ℝ hk
    · intro z
      change fderiv ℝ F v (z • k) = 0
      rw [map_smul, dfe, ContinuousLinearMap.comp_apply, hd, smul_zero]
  obtain ⟨N, hN, sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp rel
  filter_upwards [Filter.mem_of_superset (nhdsWithin_mono _ (leaf_subset _ _ _)
    (chart_open hf hX v N hN)) Subset.rfl, self_mem_nhdsWithin] with y hy hy'
  obtain ⟨w, hw, rfl⟩ := hy
  exact image_comp _ _ _ ▸ mem_image_of_mem X (sub ⟨hw, hy'.2⟩)

private theorem translate_orbit (hX : IsJointChart (leaf V s t) B s X)
    {u v : ℝ × ℝ} {r : ℝ} (he : X (line u k r) = X v) (a : ℝ) :
    X (line u k (r + a)) = X (line v k a) := by
  have h := (hX.fibers _ _).mp he
  rw [hX.fibers]
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
  simp only [line, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    at hm hn ⊢
  exact ⟨⟨m, by linarith⟩, ⟨n, by linarith⟩⟩

/-- Step C6.3. Through each point of the cut of the level `g = 0` with a
surface with Boozer angles there is a circle that is open in the cut. -/
public theorem phase_circle (hf : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    (hc : IsCompact (leaf V s t)) (hg : ContDiffOn ℝ 1 g V) (hk : k ≠ 0)
    (hd : ∀ u, fderiv ℝ g (X u) (fderiv ℝ X u k) = 0)
    (ht : ∀ x ∈ leaf V s t, g x = 0 → fderiv ℝ g x (B x) ≠ 0)
    {x : E3} (hx : x ∈ leaf (leaf V s t) g 0) :
    ∃ C ⊆ leaf (leaf V s t) g 0, x ∈ C ∧ Nonempty (Circle ≃ₜ C) ∧
      ∀ y ∈ C, C ∈ 𝓝[leaf (leaf V s t) g 0] y := by
  let S := leaf (leaf V s t) g 0
  have hS : IsCompact S := hc.of_isClosed_subset
    ((hg.continuousOn.mono (leaf_subset V s t)).preimage_isClosed_of_isClosed
      hc.isClosed (isClosed_singleton (X := ℝ) (x := 0))) (fun _ hx => hx.1)
  obtain ⟨u, hu⟩ : x ∈ range X := hX.range_eq.symm ▸ hx.1
  subst x
  let γ := X ∘ line u k
  have sub : range γ ⊆ S := by
    rintro _ ⟨a, rfl⟩
    exact ⟨chart_mem hX _, (along_line hX hg hf hd u a).trans hx.2⟩
  have op (v) (hv : g (X v) = 0) : range (X ∘ line v k) ∈ 𝓝[S] (X v) := by
    simpa [show line v k 0 = v by simp [line]] using!
      orbit_open hf hX hg hk hd ht v hv 0 univ univ_mem
  have closed : IsClosed (range γ) := by
    rw [isClosed_iff_frequently]
    intro y hy
    have hyS := closure_minimal sub hS.isClosed (mem_closure_iff_frequently.mpr hy)
    obtain ⟨v, rfl⟩ : y ∈ range X := hX.range_eq.symm ▸ hyS.1
    have ev := eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (op v hyS.2))
    obtain ⟨z, hz, he⟩ := (hy.and_eventually ev).exists
    obtain ⟨b, hb⟩ := he (sub hz)
    obtain ⟨a, rfl⟩ := hz
    refine ⟨a + -b, ?_⟩
    have hb' : X (line u k a) = X (line v k b) := hb.symm
    rw [show γ (a + -b) = _ from translate_orbit hX hb' (-b)]
    simp [line]
  refine ⟨range γ, sub, ⟨0, by simp [γ, line]⟩, ?_, ?_⟩
  · have cγ : Continuous γ := hX.contDiff.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
    apply circle_of_compact_orbit cγ (hS.of_isClosed_subset closed sub)
      (fun r A ha => nhdsWithin_mono _ sub (orbit_open hf hX hg hk hd ht u hx.2 r A ha))
    · intro h
      have dl : HasDerivAt (line u k) k 0 := by
        simpa only [line, one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const k).const_add u
      have d := (chart_differentiable hX _).hasFDerivAt.comp_hasDerivAt 0 dl
      have e : γ = fun _ => γ 0 := funext h
      have e0 : HasDerivAt γ 0 0 := e.symm ▸ hasDerivAt_const _ _
      exact hk (hX.immersion _ ((d.unique e0).trans (map_zero _).symm))
    · intro a b he r
      have h := translate_orbit hX (u := u) (k := k) (r := a) (v := line u k b) he (r - b)
      rw [show a + (r - b) = r + (a - b) by ring,
          show line (line u k b) k (r - b) = line u k r by
            simp only [line, add_assoc, ← add_smul, add_sub_cancel]] at h
      exact h
  · rintro _ ⟨a, rfl⟩
    simpa [γ] using! orbit_open hf hX hg hk hd ht u hx.2 a univ univ_mem

end QS.Analytic
