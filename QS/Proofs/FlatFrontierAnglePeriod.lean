module

public import QS.Proofs.FlatFrontierVelocity
public import QS.Proofs.FlatFrontierStrips
import QS.Proofs.FlatFrontierLifting
import QS.Proofs.FlatFrontierEstimatesChart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Tactic.LinearCombination

/-! The monodromy of each lift is a single constant on the closed strip. Thus
each first partial is periodic. We include all boundary points by unique differentiability. -/

@[expose] public section

namespace QS.FrontierStrip

open Set Filter Topology FlatCollar
open scoped ContDiff

abbrev Plane := ℝ × ℝ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure SmoothPeriod (ε L : ℝ) (f : Plane → F) : Prop where
  smooth : ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ f y
  step : ∀ y : Plane, y.1 ∈ Icc 0 ε → f (y+(0,L)) = f y

structure Lift (ε L : ℝ) (f : Plane → F) : Prop where
  smooth : ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ f y
  step : ∃ c : F, ∀ y : Plane, y.1 ∈ Icc 0 ε → f (y+(0,L)) = f y + c

variable {ε L : ℝ} {f : Plane → F}

theorem SmoothPeriod.lift (h : SmoothPeriod ε L f) : Lift ε L f :=
  ⟨h.smooth,0,fun y hy => (h.step y hy).trans (add_zero _).symm⟩

theorem Lift.diff (h : Lift ε L f) (hε : 0 < ε) (v : Plane) :
    SmoothPeriod ε L (fun y => fderiv ℝ f y v) := by
  refine ⟨fun y hy => ((h.smooth y hy).fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply
    contDiffAt_const,?_⟩
  intro y hy
  obtain ⟨c,hc⟩ := h.step
  have H : UniqueDiffOn ℝ (Icc 0 ε ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hε).prod uniqueDiffOn_univ
  have he := jets_on H (x := y) ⟨hy,trivial⟩ (f := fun z => f (z+(0,L))) (g := fun z => f z + c)
    ((h.smooth _ (by simpa using hy)).comp y (contDiffAt_id.add contDiffAt_const))
    ((h.smooth _ hy).add contDiffAt_const) (fun z hz => hc z hz.1) 1
  have hd := congrArg (fun A => A (fun _ : Fin 1 => v)) he
  simpa only [iteratedFDeriv_one_apply,fderiv_comp_add_right,fderiv_add_const] using hd

noncomputable def dm (g : Plane → F) (y : Plane) := deriv (fun z => g (y.1,z)) y.2

theorem dm_eq {y : Plane} (hf : DifferentiableAt ℝ f y) :
    dm f y = fderiv ℝ f y (0,1) :=
  by
    have h : HasDerivAt (fun z => (y.1,z)) (0,1) y.2 := (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id' y.2)
    exact (hf.hasFDerivAt.comp_hasDerivAt y.2 h).deriv

theorem chartX_eq {y : Plane} (hf : DifferentiableAt ℝ f y) :
    chartX f y = fderiv ℝ f y (1,0) :=
  by
    have h : HasDerivAt (fun z => (z,y.2)) (1,0) y.1 := (hasDerivAt_id' y.1).prodMk (hasDerivAt_const y.1 y.2)
    exact (hf.hasFDerivAt.comp_hasDerivAt y.1 h).deriv

theorem Lift.partialM (h : Lift ε L f) (hε : 0 < ε) :
    SmoothPeriod ε L (dm f) := by
  have hd := h.diff hε (0,1)
  have he (y : Plane) (hy : y.1 ∈ Icc 0 ε) :
      dm f =ᶠ[𝓝 y] fun z => fderiv ℝ f z (0,1) := by
    filter_upwards [(contDiffAt_infty.mp (h.smooth y hy) 1).eventually (by simp)] with z hz
    exact dm_eq (hz.differentiableAt (by simp))
  exact ⟨fun y hy => (hd.smooth _ hy).congr_of_eventuallyEq (he _ hy), fun y hy =>
    (he (y+(0,L)) (by simpa using hy)).self_of_nhds.trans
      ((hd.step y hy).trans (he _ hy).self_of_nhds.symm)⟩

theorem Lift.X (h : Lift ε L f) (hε : 0 < ε) :
    SmoothPeriod ε L (chartX f) := by
  have hd := h.diff hε (1,0)
  have he (y : Plane) (hy : y.1 ∈ Icc 0 ε) :
      chartX f =ᶠ[𝓝 y] fun z => fderiv ℝ f z (1,0) := by
    filter_upwards [(contDiffAt_infty.mp (h.smooth y hy) 1).eventually (by simp)] with z hz
    exact chartX_eq (hz.differentiableAt (by simp))
  exact ⟨fun y hy => (hd.smooth _ hy).congr_of_eventuallyEq (he _ hy), fun y hy =>
    (he (y+(0,L)) (by simpa using hy)).self_of_nhds.trans
      ((hd.step y hy).trans (he _ hy).self_of_nhds.symm)⟩

theorem lifts {f : Plane → ℝ} (hε : 0 < ε)
    (hs : ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ f y)
    (he : ∀ y : Plane, y.1 ∈ Icc 0 ε → SameAngle (f (y+(0,L))) (f y)) :
    Lift ε L f := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let g (y : Plane) := f (y+(0,L)) - f y
  let S := Icc 0 ε ×ˢ (univ : Set ℝ)
  have hp : IsPreconnected S := isPreconnected_Icc.prod isPreconnected_univ
  have hc : ContinuousOn g S := by
    intro y hy
    have ha : ContinuousAt (fun z : Plane => z+(0,L)) y := continuousAt_id.add continuousAt_const
    have hb : ContinuousAt (fun z => f (z+(0,L))) y :=
      (hs (y+(0,L)) (by simpa using hy.1)).continuousAt.comp (f := fun z => z+(0,L)) ha
    exact (hb.sub (hs y hy.1).continuousAt).continuousWithinAt
  have hz (y) (hy : y ∈ S) : (g y : AddCircle (2*Real.pi)) = 0 := by
    rw [show (g y : AddCircle (2*Real.pi)) = ↑(f (y+(0,L))) - ↑(f y) from AddCircle.coe_sub _ _ _,
      FlatFrontierLifting.sameAngle_iff.mp (he _ hy.1),sub_self]
  refine ⟨hs,g 0,fun y hy => ?_⟩
  have hh : g y = g 0 := (AddCircle.isCoveringMap_coe (2*Real.pi)).constOn_of_comp hp hc
    (fun z hz' w hw => (hz z hz').trans (hz w hw).symm) ⟨hy,trivial⟩
    ⟨⟨le_rfl,hε.le⟩,trivial⟩
  rw [← hh]
  exact (add_sub_cancel _ _).symm

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem base_period (hε : ε ≤ d.ε) :
    SmoothPeriod ε d.L d.base := by
  have hb (y : Plane) (hy : y.1 ∈ Icc 0 ε) :=
    d.mem_box_of_strip hv hε (y := (y.1,y.2,0)) ⟨hy,trivial⟩
  refine ⟨fun y hy => hv.base_smooth (hb y hy).1,fun y hy => ?_⟩
  simpa [base] using d.chart_add_L hv (hb y hy)

theorem angle_period {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ}
    (hθ : d.IsAngleLift ε G k θ γ) : Lift ε d.L θ ∧ Lift ε d.L γ := by
  have hd : (k.1 : ℝ) * d.M - k.2 * d.N = 1 := by unfold IsComplement at hk; exact_mod_cast hk
  let u (y : Plane) := θ y • intVec k + γ y • d.zDir
  have he (y : Plane) (hy : y.1 ∈ Icc 0 ε) :
      SameAngle (θ (y+(0,d.L))) (θ y) ∧ SameAngle (γ (y+(0,d.L))) (γ y) := by
    let x := G (d.base y)
    have ht := FlatFrontierComponents.mem_label hv
      (hG.maps _ (show d.base y ∈ d.slab ε from ⟨_,⟨hy,trivial⟩,rfl⟩))
    have hx : x = d.X (d.s x) (u y) := hθ.lift y hy
    have hh : G (d.base (y+(0,d.L))) = d.X (d.s (G (d.base (y+(0,d.L))))) (u (y+(0,d.L))) :=
      hθ.lift _ (by simpa using hy)
    rw [(base_period hv hG.le_width).step y hy] at hh
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ((hv.frontier.translation.family.chart _ ht).fibers _ _).mp
      (hh.symm.trans hx)
    simp only [u,intVec,zDir,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at ha hb
    constructor
    · refine ⟨d.M * a - d.N * b,?_⟩
      push_cast
      linear_combination (d.M : ℝ) * ha - (d.N : ℝ) * hb - (θ (y+(0,d.L)) - θ y) * hd
    · refine ⟨k.1 * b - k.2 * a,?_⟩
      push_cast
      linear_combination (k.1 : ℝ) * hb - (k.2 : ℝ) * ha - (γ (y+(0,d.L)) - γ y) * hd
  exact ⟨lifts hG.width hθ.smooth_θ (fun y hy => (he y hy).1),
    lifts hG.width hθ.smooth_γ (fun y hy => (he y hy).2)⟩

end QS.FrontierStrip
