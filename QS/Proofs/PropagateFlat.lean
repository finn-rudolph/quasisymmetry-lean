module

public import QS.Defs.AngularAction
public import QS.Defs.RotationJets
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Basic

/-! Flatness at the end of an interval of agreement for `PropagateRotation`
(`statements/PropagateRotation.md`). If a smooth field vanishes on all regular
leaves on one side of a regular leaf, every ambient derivative vanishes on that
leaf: each of its points is a limit of points on that side, since `∇s ≠ 0`. -/

public section

namespace QS

open Filter Topology Set
open scoped ContDiff

/-- The cross product with a fixed vector, as a continuous linear map. -/
noncomputable def crossLeftCLM (e : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := cross e
      map_add' := cross_add_right' e
      map_smul' := fun c v => cross_smul_right' c e v }

theorem crossLeftCLM_apply (e v : E3) : crossLeftCLM e v = cross e v := by
  simp [crossLeftCLM]

theorem rotationField_eq_crossLeftCLM (o e x : E3) :
    rotationField o e x = crossLeftCLM e (x - o) := by
  rw [crossLeftCLM_apply, rotationField]

theorem contDiff_rotationField (o e : E3) : ContDiff ℝ ∞ (rotationField o e) :=
  have h : rotationField o e = fun x => crossLeftCLM e (x - o) :=
    funext (rotationField_eq_crossLeftCLM o e)
  h ▸ (crossLeftCLM e).contDiff.comp (contDiff_id.sub contDiff_const)

/-- A smooth map that vanishes on an open set `W` has all iterated derivatives zero at every
point of the closure of `W` where it is smooth. -/
theorem iteratedFDeriv_eq_zero_of_mem_closure {V W : Set E3} (hV : IsOpen V) (hW : IsOpen W)
    {F : E3 → E3} (hF : ContDiffOn ℝ ∞ F V) (hzero : ∀ y ∈ W, F y = 0) {x : E3} (hxV : x ∈ V)
    (hx : x ∈ closure W) (m : ℕ) : iteratedFDeriv ℝ m F x = 0 := by
  have hcont : ContinuousAt (iteratedFDeriv ℝ m F) x :=
    (hF.contDiffAt (hV.mem_nhds hxV)).continuousAt_iteratedFDeriv (mod_cast le_top)
  have h0 : ∀ y ∈ W, iteratedFDeriv ℝ m F y = 0 := by
    intro y hy
    have hev : F =ᶠ[𝓝 y] fun _ => (0 : E3) := Filter.eventually_of_mem (hW.mem_nhds hy) hzero
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
    cases m with
    | zero => ext; simp
    | succ m => simp
  have hmem := hcont.continuousWithinAt.mem_closure_image hx
  have hsub : (iteratedFDeriv ℝ m F) '' W ⊆ {0} := by
    rintro _ ⟨y, hy, rfl⟩
    exact h0 y hy
  have := closure_mono hsub hmem
  rwa [closure_singleton] at this

theorem fderiv_ne_zero_of_gradient_ne_zero {s : E3 → ℝ} {x : E3} (h : gradient s x ≠ 0) :
    fderiv ℝ s x ≠ 0 := by
  intro h0
  apply h
  simp [gradient, h0]

/-- A point of a regular level is a limit of points just below the level. -/
theorem mem_closure_below {V : Set E3} (hV : IsOpen V) {s : E3 → ℝ} {x : E3} (hxV : x ∈ V)
    (hcont : ContinuousAt s x) (hgrad : fderiv ℝ s x ≠ 0) {c : ℝ} (hc : c < s x) :
    x ∈ closure (V ∩ s ⁻¹' Ioo c (s x)) := by
  by_contra h
  rw [mem_closure_iff_nhds] at h
  push Not at h
  obtain ⟨N, hN, hempty⟩ := h
  apply hgrad
  apply IsLocalMin.fderiv_eq_zero
  show ∀ᶠ y in 𝓝 x, s x ≤ s y
  filter_upwards [hN, hV.mem_nhds hxV, hcont.eventually (Ioi_mem_nhds hc)] with y hyN hyV hyc
  by_contra hlt
  push Not at hlt
  exact (Set.eq_empty_iff_forall_notMem.mp hempty) y ⟨hyN, hyV, hyc, hlt⟩

/-- A point of a regular level is a limit of points just above the level. -/
theorem mem_closure_above {V : Set E3} (hV : IsOpen V) {s : E3 → ℝ} {x : E3} (hxV : x ∈ V)
    (hcont : ContinuousAt s x) (hgrad : fderiv ℝ s x ≠ 0) {d : ℝ} (hd : s x < d) :
    x ∈ closure (V ∩ s ⁻¹' Ioo (s x) d) := by
  by_contra h
  rw [mem_closure_iff_nhds] at h
  push Not at h
  obtain ⟨N, hN, hempty⟩ := h
  apply hgrad
  apply IsLocalMax.fderiv_eq_zero
  show ∀ᶠ y in 𝓝 x, s y ≤ s x
  filter_upwards [hN, hV.mem_nhds hxV, hcont.eventually (Iio_mem_nhds hd)] with y hyN hyV hyd
  by_contra hlt
  push Not at hlt
  exact (Set.eq_empty_iff_forall_notMem.mp hempty) y ⟨hyN, hyV, hlt, hyd⟩

/-- Flatness on a leaf from agreement on every leaf over an open interval `O` whose closure
reaches the leaf, in the sense that each point of the leaf is a limit of points labelled in `O`. -/
theorem matchesRotationToAllOrders_of_closure {V : Set E3} {s : E3 → ℝ} {K : E3 → E3} {o e : E3}
    {O : Set ℝ} {t : ℝ} (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V) (hO : IsOpen O)
    (hK : ContDiffOn ℝ ∞ K V) (hmatch : MatchesRotationOn V s O K o e)
    (hcl : ∀ x ∈ leaf V s t, x ∈ closure (V ∩ s ⁻¹' O)) :
    MatchesRotationToAllOrders (leaf V s t) K o e := by
  intro x hx m
  refine iteratedFDeriv_eq_zero_of_mem_closure hV (hs.continuousOn.isOpen_inter_preimage hV hO)
    (hK.sub (contDiff_rotationField o e).contDiffOn) (fun y hy => ?_) hx.1 (hcl x hx) m
  rw [sub_eq_zero]
  exact hmatch (s y) hy.2 ⟨hy.1, rfl⟩

/-- Agreement on the leaves over `(c, t)` gives agreement to all orders on the leaf at `t`. -/
theorem matchesRotationToAllOrders_of_below {V : Set E3} {s : E3 → ℝ} {K : E3 → E3} {o e : E3}
    {c t : ℝ} (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V) (hreg : ∀ x ∈ V, gradient s x ≠ 0)
    (hK : ContDiffOn ℝ ∞ K V) (hct : c < t) (hmatch : MatchesRotationOn V s (Ioo c t) K o e) :
    MatchesRotationToAllOrders (leaf V s t) K o e := by
  refine matchesRotationToAllOrders_of_closure hV hs isOpen_Ioo hK hmatch fun x hx => ?_
  have hxt : s x = t := hx.2
  have := mem_closure_below hV hx.1 (hs.contDiffAt (hV.mem_nhds hx.1)).continuousAt
    (fderiv_ne_zero_of_gradient_ne_zero (hreg x hx.1)) (hxt ▸ hct)
  rwa [hxt] at this

/-- Agreement on the leaves over `(t, d)` gives agreement to all orders on the leaf at `t`. -/
theorem matchesRotationToAllOrders_of_above {V : Set E3} {s : E3 → ℝ} {K : E3 → E3} {o e : E3}
    {t d : ℝ} (hV : IsOpen V) (hs : ContDiffOn ℝ ∞ s V) (hreg : ∀ x ∈ V, gradient s x ≠ 0)
    (hK : ContDiffOn ℝ ∞ K V) (htd : t < d) (hmatch : MatchesRotationOn V s (Ioo t d) K o e) :
    MatchesRotationToAllOrders (leaf V s t) K o e := by
  refine matchesRotationToAllOrders_of_closure hV hs isOpen_Ioo hK hmatch fun x hx => ?_
  have hxt : s x = t := hx.2
  have := mem_closure_above hV hx.1 (hs.contDiffAt (hV.mem_nhds hx.1)).continuousAt
    (fderiv_ne_zero_of_gradient_ne_zero (hreg x hx.1)) (hxt ▸ htd)
  rwa [hxt] at this

end QS
