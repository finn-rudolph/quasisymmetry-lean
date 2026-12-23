module

public import QS.Proofs.OpenLineDense
public import QS.Proofs.OpenLineAccumulation
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The rank bound (step B8)

The observables are the time translates `F ∘ Φ_i` of the squared strength,
analytic functions on the solid. In a frame map the flow is a translation,
so the differential of `F ∘ Φ_i` on a frame vector at `x` is the slope of
`F` at `Φ_i x`. On a quasisymmetric surface one fixed nonzero frame vector
annihilates `F`, hence all observables. So any three of their gradients
are linearly dependent there. This determinant is analytic and vanishes on
accumulating surfaces, hence on the solid (step B7). This is the only use
of the accumulating quasisymmetric surfaces.
-/

@[expose] public section

namespace QS.OpenLine

open Filter Set Topology SmoothFlow JointBoozer Analytic
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}
    {x : E3} {t : ℝ}

/-- The observable `F ∘ Φ_i`: the squared strength after time `i` along the field line. -/
noncomputable def wave (B : E3 → E3) (φ : ℝ × E3 → E3) (i : ℝ) (x : E3) : ℝ := F B (φ (i,x))

/-- The observables are analytic on the solid. -/
theorem wave_analytic (hb : AnalyticOnNhd ℝ B U) (hf : AnalyticFlow (Y B) U φ) (i : ℝ) :
    AnalyticOnNhd ℝ (wave B φ i) U :=
  fun _ hx => (F_analytic hb _ (hf.mem hx i)).comp_of_eq (f := fun z => φ (i,z))
    ((hf.analytic hx i).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) rfl

/-- Following the line for time `r` shifts the index of an observable by `r`. -/
theorem wave_shift (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (i r : ℝ) :
    wave B φ i (φ (r,x)) = wave B φ (i+r) x := by simp [wave, hf.add hx]

/-- If the current is tangent, every flux surface has Boozer angles. -/
theorem leaf_chart (h : IsNestedEquilibrium U Γ B p s) (hj : TangentCurrent U Γ B s)
    (ht : t ∈ s '' (U \ Γ)) : ∃ X, IsJointChart (leaf (U \ Γ) s t) B s X :=
  exists_jointChart_of_current (frameHyp h) (fun _ hx => h.equilibrium.solenoidal _ hx.1.1)
    (fun _ hx => hj _ hx.1) (h.label.compact _ ht) (h.label.connected _ ht)

/-- The differential of the observable `F ∘ Φ_i` on a frame vector at `x`
is the slope of `F` in the same frame direction at `Φ_i x`. -/
theorem wave_slope (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hj : TangentCurrent U Γ B s)
    (hx : x ∈ U \ Γ) (i : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (wave B φ i) x (frameField B s v.1 v.2 x) = slope B s v (φ (i,x)) := by
  obtain ⟨X, hX, h0, -⟩ := leaf_frame h hj (show x ∈ leaf (U \ Γ) s (s x) from ⟨hx, rfl⟩)
  let a := (i, (0 : ℝ))
  have he : wave B φ i ∘ X = (F B ∘ X) ∘ (fun u => a + u) := by
    funext u
    exact congrArg (F B) (frame_flow hf sdiff_subset hX u i)
  have hc := hX.smooth.differentiable one_ne_zero
  have hw := (wave_analytic hb hf i _ (hX.mem 0).1.1).differentiableAt
  have hA := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ × ℝ)).const_add a
  have hl := congrArg (fun L => L v) (hw.hasFDerivAt.comp 0 (hc 0).hasFDerivAt).fderiv
  have hd0 : DifferentiableAt ℝ (F B ∘ X) (a + (0 : ℝ × ℝ)) := by
    rw [add_zero]
    exact ((F_analytic hb _ (hX.mem a).1.1).differentiableAt).comp a (hc a)
  have hr := congrArg (fun L => L v) (hd0.hasFDerivAt.comp 0 (f := fun z => a + z) hA).fderiv
  rw [add_zero] at hr
  rw [he] at hl
  have hq := hl.symm.trans hr
  rw [fderiv_comp a (F_analytic hb _ (hX.mem a).1.1).differentiableAt (hc a)] at hq
  have ht : φ (i,x) = X a := by rw [← h0, frame_flow hf sdiff_subset hX, add_zero]
  rw [ht]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hX.deriv, h0]
    using! hq

/-- The rank bound: any three gradients of observables are linearly
dependent at every point. -/
def RankBound (B : E3 → E3) (φ : ℝ × E3 → E3) (U : Set E3) : Prop :=
  ∀ i j k : ℝ, ∀ x ∈ U, inner ℝ (gradient (wave B φ k) x)
    (cross (gradient (wave B φ i) x) (gradient (wave B φ j) x)) = 0

private theorem triple_zero {a b c v : E3} (hn : v ≠ 0)
    (ha : inner ℝ a v = 0) (hb : inner ℝ b v = 0) (hc : inner ℝ c v = 0) :
    inner ℝ c (cross a b) = 0 := by
  rw [real_inner_comm] at ha hb
  have hv := smul_of_inner_eq_zero ha hb
  by_cases hab : cross a b = 0
  · rw [hab, inner_zero_right]
  have hne : inner ℝ v (cross a b) ≠ 0 := by
    intro he
    rw [he, zero_smul] at hv
    exact smul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hab)) hn hv
  have he := congrArg (inner ℝ c) hv
  rw [inner_smul_right, inner_smul_right, hc, mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hne

/-- Step B8. If the quasisymmetric surfaces accumulate at an attained label
or at the axis, the rank bound holds on the solid. -/
theorem rank_of_accumulation (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hj : TangentCurrent U Γ B s)
    (ha : ∃ t₀ ∈ insert 0 (s '' (U \ Γ)), AccPt t₀ (𝓟 (quasisymmetricLabels U Γ B s))) :
    RankBound B φ U := by
  obtain ⟨t₀, ht₀, hT⟩ := ha
  intro i j k
  have hgrad (r : ℝ) (x : E3) (hx : x ∈ U) :
      ContDiffAt ℝ ω (gradient (wave B φ r)) x :=
    contDiffAt_gradient (wave_analytic hb hf r x hx).contDiffAt
  refine zero_of_accumulation h (g := fun x => inner ℝ (gradient (wave B φ k) x)
      (cross (gradient (wave B φ i) x) (gradient (wave B φ j) x)))
    (fun x hx => ((hgrad k x hx).inner ℝ (contDiffAt_cross (hgrad i x hx) (hgrad j x hx))).analyticAt)
    ht₀ (T := quasisymmetricLabels U Γ B s) ?_ hT ?_
  · rintro t ⟨⟨x, hx, rfl⟩, -⟩
    exact h.label.pos x hx
  rintro t ⟨ht,hQ⟩ x hx
  obtain ⟨X, hX⟩ := leaf_chart h hj ht
  obtain ⟨v, hv, hdir⟩ := (quasisymmetricOn_iff_slope (frameHyp h) hX).mp hQ
  let w := frameField B s v.1 v.2 x
  have hn : w ≠ 0 := by
    intro he
    have hc := frame_coeff (frameHyp h) hx.1 v
    rw [show frameField B s v.1 v.2 x = 0 from he, inner_zero_right, cross_zero_right,
      inner_zero_right, zero_div] at hc
    exact hv (Prod.ext hc.1.symm hc.2.symm)
  have hk (r) : inner ℝ (gradient (wave B φ r) x) w = 0 := by
    rw [← fderiv_eq_inner_gradient, wave_slope h hb hf hj hx.1 r v]
    exact hdir _ (on_leaf h hf hx _)
  exact triple_zero hn (hk i) (hk j) (hk k)

end QS.OpenLine
