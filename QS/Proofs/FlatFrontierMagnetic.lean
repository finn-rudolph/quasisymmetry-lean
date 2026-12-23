module

public import QS.Proofs.FlatFrontierTorus
import QS.Proofs.JointBoozerActionVector
import QS.Lib.Vector3
import QS.Proofs.FamilyTranslationBasic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! In marked coordinates, the coefficient of the magnetic Lie derivative is the angle derivative
of the transverse magnetic form. -/

@[expose] public section

namespace QS.FrontierJets

open Set Filter Topology JointBoozer FlatCollar
open scoped ContDiff

noncomputable def labelTangent (d : FlatCollar) (q : Coord) :=
  fderiv ℝ (Function.uncurry d.X) q (1,0)

noncomputable def magForm (d : FlatCollar) (q : Coord) :=
  inner ℝ (d.B (Function.uncurry d.X q)) (labelTangent d q)

variable {d : FlatCollar} (hv : d.Valid) {t : ℝ} (ht : t ∈ d.I)
include hv ht

theorem label_rate (u : ℝ × ℝ) :
    inner ℝ (gradient d.s (d.X t u)) (labelTangent d (t,u)) = 1 := by
  let X := Function.uncurry d.X
  have hX := hv.frontier.translation.family
  have hI := hv.frontier.band.label
  have he : d.s ∘ X =ᶠ[𝓝 (t,u)] Prod.fst := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hI.interval_open.mem_nhds ht)] with z hz
    exact (chart_mem (hX.chart _ hz) z.2).2
  have hx := (family_contDiffAt hI.interval_open hX ht u).differentiableAt (by simp)
  have hy := (hI.smooth.contDiffAt
    (hI.isOpen.mem_nhds (chart_mem (hX.chart _ ht) u).1)).differentiableAt (by simp)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (t,u) (f := X) hy hx, fderiv_fst] at hd
  rw [← fderiv_eq_inner_gradient]
  exact DFunLike.congr_fun hd ((1,0) : Coord)

theorem mag_torus : Torus t (magForm d) := by
  have hX := hv.frontier.translation.family
  have hI := hv.frontier.band.label
  constructor
  · intro u
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hI.interval_open.mem_nhds ht)] with z hz
    have hs := family_contDiffAt hI.interval_open hX hz z.2
    have hb := (hv.frontier.band.equilibrium.field_smooth.contDiffAt
      (hI.isOpen.mem_nhds (chart_mem (hX.chart _ hz) z.2).1)).comp z hs
    exact hb.inner ℝ ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  · intro u k
    filter_upwards [hI.interval_open.mem_nhds ht] with r hr
    have he : (fun a => d.X a (u + (2 * Real.pi) • intVec k)) =ᶠ[𝓝 r] fun a => d.X a u :=
      eventually_of_mem (hI.interval_open.mem_nhds hr)
        (fun a ha => FlatFrontierComponents.period_shift hv ha u k)
    have hd (v : ℝ × ℝ) : deriv (fun a => d.X a v) r = labelTangent d (r,v) := by
      have hf := ((family_contDiffAt hI.interval_open hX hr v).differentiableAt
        (by simp)).hasFDerivAt
      have hl : HasDerivAt (fun z => (z,v)) (1,0) r := (hasDerivAt_id r).prodMk (hasDerivAt_const r v)
      exact (hf.comp_hasDerivAt r hl).deriv
    have he' := he.deriv_eq
    rw [hd, hd] at he'
    simp only [magForm, Function.uncurry_apply_pair, he.eq_of_nhds, he']

theorem gen_angle (u : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry d.X) (t,u) (0,d.zDir) = d.Z (d.X t u) := by
  have hx := (family_contDiffAt hv.frontier.band.label.interval_open
    hv.frontier.translation.family ht u).differentiableAt (by simp)
  rw [← fderiv_slice hx]
  exact (Translation.orbit_vec hv.frontier.translation ht u).1.symm

theorem label_angle (u : ℝ × ℝ) :
    fderiv ℝ (labelTangent d) (t,u) (0,d.zDir) =
      fderiv ℝ d.Z (d.X t u) (labelTangent d (t,u)) := by
  let X := Function.uncurry d.X
  have hI := hv.frontier.band.label
  have hX := hv.frontier.translation.family
  have hs := family_contDiffAt hI.interval_open hX ht u
  have hz := (hv.frontier.translation.action.generator_smooth.contDiffAt
    (hI.isOpen.mem_nhds (chart_mem (hX.chart t ht) u).1)).differentiableAt (by simp)
  have hd := ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he : (ContinuousLinearMap.apply ℝ E3 ((0,d.zDir) : Coord) ∘ fderiv ℝ X)
      =ᶠ[𝓝 (t,u)] d.Z ∘ X := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hI.interval_open.mem_nhds ht)] with z hz'
    exact gen_angle hv hz' z.2
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [ContinuousLinearMap.comp_hasFDerivAt _ hd |>.fderiv, fderiv_comp (t,u) (f := X) hz
    (hs.differentiableAt (by simp))] at he'
  change fderiv ℝ (ContinuousLinearMap.apply ℝ E3 ((1,0) : Coord) ∘ fderiv ℝ X)
    (t,u) (0,d.zDir) = _
  rw [(ContinuousLinearMap.comp_hasFDerivAt _ hd).fderiv]
  exact (hs.isSymmSndFDerivAt (by simp) (0,d.zDir) (1,0)).trans
    (DFunLike.congr_fun he' ((1,0) : Coord))

theorem magnetic_primitive (u : ℝ × ℝ) :
    D (0,d.zDir) (magForm d) (t,u) = d.l (d.X t u) := by
  have hI := hv.frontier.band.label
  have hX := hv.frontier.translation.family
  have hs := family_contDiffAt hI.interval_open hX ht u
  have hx := (chart_mem (hX.chart t ht) u).1
  have hB := ((hv.frontier.band.equilibrium.field_smooth.contDiffAt
    (hI.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hY : DifferentiableAt ℝ (labelTangent d) (t,u) :=
    ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hb := hB.comp (t,u) (hs.differentiableAt (by simp)).hasFDerivAt
  have he := hv.form _ hx (labelTangent d (t,u))
  rw [label_rate hv ht, mul_one] at he
  unfold D magForm
  erw [(hb.inner ℝ hY.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    gen_angle hv ht, label_angle hv ht]
  rw [add_comm]
  exact he

theorem magnetic_near (u : ℝ × ℝ) :
    ∀ᶠ z in 𝓝 (t,u), d.l (Function.uncurry d.X z) = D (0,d.zDir) (magForm d) z := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (hv.frontier.band.label.interval_open.mem_nhds ht)] with z hz
  exact (magnetic_primitive hv hz z.2).symm

end QS.FrontierJets
