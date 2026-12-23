module

public import QS.Proofs.OpenLineRank
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! # The criterion on a surface with dense lines (step B9)

Let the lines of a flux surface be dense. If at one point some nonzero
frame vector annihilates all observables `F ∘ Φ_i`, then the corresponding
slope of `F` vanishes along the line through the point, hence on the
surface, and the field is quasisymmetric there. Otherwise, at each point
of the surface two observables have independent differentials on the
tangent plane. Together with the label they are local coordinates of
space, and their values on the surface fill an open set of the plane.
-/

@[expose] public section

namespace QS.OpenLine

open Filter Set Topology SmoothFlow JointBoozer Analytic
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}
    {x : E3} {t i j : ℝ}

/-- The pair of observables `(F ∘ Φ_i, F ∘ Φ_j)`. -/
noncomputable def pair (B : E3 → E3) (φ : ℝ × E3 → E3) (i j : ℝ) (x : E3) : ℝ × ℝ :=
  (wave B φ i x, wave B φ j x)

/-- The triple `(s, F ∘ Φ_i, F ∘ Φ_j)`. -/
noncomputable def coords (B : E3 → E3) (s : E3 → ℝ) (φ : ℝ × E3 → E3)
    (i j : ℝ) (x : E3) : ℝ × ℝ × ℝ := (s x, pair B φ i j x)

/-- The pair `(F ∘ Φ_i, F ∘ Φ_j)` is analytic on the solid. -/
theorem pair_analytic (hb : AnalyticOnNhd ℝ B U) (hf : AnalyticFlow (Y B) U φ) (i j : ℝ) :
    AnalyticOnNhd ℝ (pair B φ i j) U := fun x hx =>
  (wave_analytic hb hf i x hx).prod (wave_analytic hb hf j x hx)

/-- The triple is smooth at every regular point. -/
theorem coords_smooth (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U \ Γ) (i j : ℝ) :
    ContDiffAt ℝ ∞ (coords B s φ i j) x :=
  ((frameHyp h).contDiffAt_label hx).prodMk (pair_analytic hb hf i j _ hx.1).contDiffAt

/-- The differential of the triple, component by component. -/
theorem coords_deriv (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U \ Γ) (i j : ℝ) (v : E3) :
    fderiv ℝ (coords B s φ i j) x v =
      (fderiv ℝ s x v, fderiv ℝ (wave B φ i) x v, fderiv ℝ (wave B φ j) x v) := by
  have hd := ((frameHyp h).contDiffAt_label hx).differentiableAt (by simp)
  have he := hd.hasFDerivAt.prodMk ((wave_analytic hb hf i _ hx.1).differentiableAt.hasFDerivAt.prodMk
    (wave_analytic hb hf j _ hx.1).differentiableAt.hasFDerivAt)
  exact congrArg (fun L => L v) he.fderiv

/-- Two members of a separating family of functionals on the plane suffice. -/
private theorem two_test (D : ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (h : ∀ v, v ≠ 0 → ∃ i, D i v ≠ 0) : ∃ i j, ∀ v, D i v = 0 → D j v = 0 → v = 0 := by
  obtain ⟨i, hi⟩ := h (1,0) (by simp)
  let a := D i (1,0)
  let b := D i (0,1)
  have ha : a ≠ 0 := hi
  let k := (-b, a)
  obtain ⟨j, hj⟩ := h k (fun e => ha (congrArg Prod.snd e))
  refine ⟨i, j, ?_⟩
  intro v hv hw
  have he : v.1 * a + v.2 * b = 0 := by
    conv at hv => lhs; arg 2; rw [show v = v.1 • ((1 : ℝ),(0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp]
    simpa only [a, b, map_add, map_smul, smul_eq_mul] using hv
  have hd : a • v = v.2 • k := by
    ext
    · simp [k]; linarith
    · simp [k, mul_comm]
  have hv2 : v.2 = 0 := by
    have hh := congrArg (D j) hd
    rw [map_smul, map_smul, hw, smul_zero, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right hj
  rw [hv2, zero_smul] at hd
  exact (smul_eq_zero.mp hd).resolve_left ha

/-- If one nonzero frame vector at one point annihilates all observables,
and the lines of the surface are dense, the field is quasisymmetric on it. -/
theorem qs_of_common_null (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hj : TangentCurrent U Γ B s)
    (hx : x ∈ leaf (U \ Γ) s t) (hd : DenseLines φ (leaf (U \ Γ) s t))
    {v : ℝ × ℝ} (hv : v ≠ 0) (hn : ∀ i, fderiv ℝ (wave B φ i) x (frameField B s v.1 v.2 x) = 0) :
    IsQuasisymmetricOn (leaf (U \ Γ) s t) B s := by
  obtain ⟨X, hX⟩ := leaf_chart h hj (show t ∈ s '' (U \ Γ) from ⟨_, hx⟩)
  refine (quasisymmetricOn_iff_slope (frameHyp h) hX).mpr ⟨v, hv, fun y hy => ?_⟩
  have hc : ContinuousAt (slope B s v) y := (contDiffAt_slope (n := 1)
    (((frameHyp h).contDiffAt_field hy.1).of_le (by simp))
    (((frameHyp h).contDiffAt_label hy.1).of_le (by simp)) (h.nonzero _ hy.1.1) v).continuousAt
  by_contra he
  obtain ⟨z, hz, i, rfl⟩ := mem_closure_iff_nhds.mp (hd _ hx hy) _ (hc.eventually_ne he)
  exact hz ((wave_slope h hb hf hj hx.1 i v).symm.trans (hn i))

/-- Step B9. At each point of a surface with dense lines on which the field
is not quasisymmetric, the label and two observables have an injective
differential: they are local coordinates. -/
theorem good_of_not_qs (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hj : TangentCurrent U Γ B s)
    (hx : x ∈ leaf (U \ Γ) s t) (hd : DenseLines φ (leaf (U \ Γ) s t))
    (hn : ¬ IsQuasisymmetricOn (leaf (U \ Γ) s t) B s) :
    ∃ i j, Function.Injective (fderiv ℝ (coords B s φ i j) x) := by
  obtain ⟨X, hX, h0, -⟩ := leaf_frame h hj hx
  let D (i : ℝ) := (fderiv ℝ (wave B φ i) x).comp (fderiv ℝ X 0)
  have he (i) (v : ℝ × ℝ) :
      D i v = fderiv ℝ (wave B φ i) x (frameField B s v.1 v.2 x) := by
    simp [D, hX.deriv, h0]
  have hsep (v) (hv : v ≠ 0) : ∃ i, D i v ≠ 0 := by
    by_contra! hno
    exact hn (qs_of_common_null h hb hf hj hx hd hv fun i => (he i v).symm.trans (hno i))
  obtain ⟨i, j, htest⟩ := two_test D hsep
  refine ⟨i, j, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro w hw
  rw [coords_deriv h hb hf hx.1] at hw
  have hsw : inner ℝ (gradient s x) w = 0 := by
    rw [← fderiv_eq_inner_gradient]
    exact congrArg Prod.fst hw
  let v := (inner ℝ (B x) w, cForm B s x w)
  have hfr : w = frameField B s v.1 v.2 x :=
    eq_frameField (h.nonzero _ hx.1.1) (h.label.tangent _ hx.1) (h.label.regular _ hx.1) hsw
  have heq : v = 0 := htest v (by rw [he, ← hfr]; exact congrArg (fun z => z.2.1) hw)
    (by rw [he, ← hfr]; exact congrArg (fun z => z.2.2) hw)
  rw [hfr, heq]
  exact frameField_zero _ _ _

/-- Where the label and two observables are local coordinates, the values
of the two observables on the surface contain an open set of the plane. -/
theorem pair_has_interior (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ leaf (U \ Γ) s t)
    (hi : Function.Injective (fderiv ℝ (coords B s φ i j) x)) :
    (interior (pair B φ i j '' leaf (U \ Γ) s t)).Nonempty := by
  have hd := coords_smooth h hb hf hx.1 i j
  have hs := hd.hasStrictFDerivAt (hd.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ E3 = Module.finrank ℝ (ℝ × ℝ × ℝ) by simp)).mp hi
  have him : coords B s φ i j '' (U \ Γ) ∈ 𝓝 (coords B s φ i j x) := by
    rw [← hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)]
    exact image_mem_map ((Analytic.isOpen_regular h).mem_nhds hx.1)
  refine ⟨pair B φ i j x, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hct : ContinuousAt (fun z : ℝ × ℝ => (s x,z)) (pair B φ i j x) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hct.preimage_mem_nhds him] with z hz
  obtain ⟨y, hy, he⟩ := hz
  exact ⟨y, ⟨hy, (congrArg Prod.fst he).trans hx.2⟩, congrArg Prod.snd he⟩

end QS.OpenLine
