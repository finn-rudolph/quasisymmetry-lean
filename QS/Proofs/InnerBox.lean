module

public import QS.Proofs.InnerRank
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Flow boxes (step C4.4)

Around a point `x` take an analytic surface `P(q, r)` through `x` whose
two tangent vectors at `x` are orthogonal to each other and to `B`. Then
`(q, r, t) ↦ Φ_t(P(q, r))`, with the flow of `B`, is an analytic chart at
`x`. The innermost set is a union of lines, so in this chart membership
depends on `(q, r)` only.
-/

public section

namespace QS.Inner

open Set Filter Topology SmoothFlow
open scoped ContDiff

/-- The analytic inverse function theorem in equal dimensions: an analytic
map with injective derivative at `x` is a local homeomorphism with
analytic inverse. -/
theorem inverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {x : E} (h : AnalyticAt ℝ f x)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hi : ∀ z, fderiv ℝ f x z = 0 → z = 0) :
    ∃ e : OpenPartialHomeomorph E F, ⇑e = f ∧ x ∈ e.source ∧ AnalyticAt ℝ e.symm (f x) := by
  let L := fderiv ℝ f x
  have inj : Function.Injective L := fun a b he => sub_eq_zero.mp
    (hi (a-b) ((map_sub L a b).trans (sub_eq_zero.mpr he)))
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp inj⟩).toContinuousLinearEquiv
  have hf : HasStrictFDerivAt f (A : E →L[ℝ] F) x := h.hasStrictFDerivAt
  let e := hf.toOpenPartialHomeomorph f
  have hx : x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  exact ⟨e, rfl, hx, e.analyticAt_symm' (i := A) hx h hf.hasFDerivAt.fderiv⟩

/-- The cross product of two nonzero orthogonal vectors is not zero. -/
theorem perp_ne {a b : E3} (ha : a ≠ 0) (hb : b ≠ 0) (hab : inner ℝ a b = 0) :
    cross a b ≠ 0 := by
  intro h
  have he := norm_cross_sq_eq a b
  rw [h, norm_zero, hab, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at he
  exact (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hb))) he.symm

private theorem perp_indep {a b c : E3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : inner ℝ a b = 0) (hac : inner ℝ a c = 0) (hbc : inner ℝ b c = 0)
    {q r t : ℝ} (he : q • a + r • b + t • c = 0) : (q,r,t) = (0 : Space) := by
  have h1 := congrArg (inner ℝ a) he
  have h2 := congrArg (inner ℝ b) he
  have h3 := congrArg (inner ℝ c) he
  simp only [inner_add_right, inner_smul_right, hab, hac, hbc, inner_eq_zero_symm.mp hab,
    inner_eq_zero_symm.mp hac, inner_eq_zero_symm.mp hbc, inner_zero_right,
    mul_zero, add_zero, zero_add] at h1 h2 h3
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_right (inner_self_ne_zero.mpr ha))
    (Prod.ext ((mul_eq_zero.mp h2).resolve_right (inner_self_ne_zero.mpr hb))
      ((mul_eq_zero.mp h3).resolve_right (inner_self_ne_zero.mpr hc)))

variable {U Γ G L : Set E3} {B : E3 → E3} {m : E3 → ℝ} {D : ℕ → Set E3}
    {φ : ℝ × E3 → E3} {x a b : E3}

/-- The flow box: `(q, r, t) ↦ Φ_t(P(q, r))` is a chart at `x` if the two
tangent vectors of `P` at `x` are nonzero, orthogonal, and orthogonal to
`B x`. -/
theorem box (h : AnalyticFlow B U φ) (hx : x ∈ U) (hn : B x ≠ 0)
    {P : ℝ × ℝ → E3} (hp : AnalyticAt ℝ P 0) (he : P 0 = x)
    (ha : HasDerivAt (fun q => P (q,0)) a 0) (hb : HasDerivAt (fun r => P (0,r)) b 0)
    (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : inner ℝ a b = 0)
    (h4 : inner ℝ a (B x) = 0) (h5 : inner ℝ b (B x) = 0) :
    ∃ e : OpenPartialHomeomorph Space E3, 0 ∈ e.source ∧ e 0 = x ∧
      ∀ z, e z = φ (z.2.2, P (z.1,z.2.1)) := by
  let f := fun z : Space => φ (z.2.2, P (z.1,z.2.1))
  have hpx : P (0,0) = x := he
  have he' : f 0 = x := (congrArg (fun y => φ (0,y)) hpx).trans (h.zero hx)
  have han : AnalyticAt ℝ f 0 := by
    have H : AnalyticAt ℝ φ (0,P (0,0)) := hpx.symm ▸ h.analytic hx 0
    exact H.comp (f := fun z : Space => (z.2.2,P (z.1,z.2.1))) ((analyticAt_snd.comp analyticAt_snd).prod
      (hp.comp (f := fun z : Space => (z.1,z.2.1)) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))))
  have hz : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), φ (0,P z) = P z :=
    (hp.continuousAt.eventually (h.isOpen.eventually_mem (show P 0 ∈ U by rwa [he]))).mono
      fun _ hh => h.zero hh
  have df := han.differentiableAt.hasFDerivAt
  have dc := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have di := hasDerivAt_id' (0 : ℝ)
  have da : fderiv ℝ f 0 (1,0,0) = a := by
    refine (df.comp_hasDerivAt 0 (di.prodMk (dc.prodMk dc))).unique (ha.congr_of_eventuallyEq ?_)
    exact (di.prodMk dc).continuousAt.eventually hz
  have db : fderiv ℝ f 0 (0,1,0) = b := by
    refine (df.comp_hasDerivAt 0 (dc.prodMk (di.prodMk dc))).unique (hb.congr_of_eventuallyEq ?_)
    exact (dc.prodMk di).continuousAt.eventually hz
  have dt : fderiv ℝ f 0 (0,0,1) = B x := by
    have hd := h.deriv hx 0
    rw [h.zero hx] at hd
    refine (df.comp_hasDerivAt 0 (dc.prodMk (dc.prodMk di))).unique (hd.congr_of_eventuallyEq ?_)
    exact .of_forall fun r => congrArg (fun y => φ (r,y)) hpx
  have hi : ∀ z, fderiv ℝ f 0 z = 0 → z = 0 := by
    rintro ⟨q,r,t⟩ hq
    have eq : ((q,r,t) : Space) = q • (1,0,0) + r • (0,1,0) + t • (0,0,1) := by
      simp [Prod.smul_mk, Prod.mk_add_mk]
    rw [eq, map_add, map_add, map_smul, map_smul, map_smul, da, db, dt] at hq
    exact perp_indep h1 h2 hn h3 h4 h5 hq
  obtain ⟨e, ee, hh, -⟩ := inverse han (by simp [Space, E3, Module.finrank_prod]) hi
  exact ⟨e, hh, ee.symm ▸ he', fun z => congrFun ee z⟩

/-- In a flow box a point is in `G` exactly when its base point on the surface is. -/
theorem Core.box_mem (g : Core U m G D) (h : AnalyticFlow B U φ)
    (hm : AnalyticOnNhd ℝ m U) (ht : ∀ z ∈ U, inner ℝ (B z) (gradient m z) = 0)
    {P : ℝ × ℝ → E3} (hp : AnalyticAt ℝ P 0) (hu : P 0 ∈ U)
    {e : OpenPartialHomeomorph Space E3} (he : ∀ z, e z = φ (z.2.2, P (z.1,z.2.1))) :
    ∀ᶠ z in 𝓝 (0 : Space), e z ∈ G ↔ P (z.1,z.2.1) ∈ G := by
  have hc : ContinuousAt (fun z : Space => P (z.1,z.2.1)) 0 :=
    hp.continuousAt.comp (f := fun z : Space => (z.1,z.2.1)) (continuousAt_fst.prodMk_nhds (continuousAt_fst.comp continuousAt_snd))
  filter_upwards [hc.eventually (h.isOpen.eventually_mem hu)] with z hz
  rw [he]
  refine ⟨fun hG => ?_, fun hG => g.flow h hm ht hG _⟩
  have H := g.flow h hm ht hG (-z.2.2)
  rwa [← h.add hz, neg_add_cancel, h.zero hz] at H

end QS.Inner
