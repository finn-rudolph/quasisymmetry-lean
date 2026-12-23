module

public import QS.Proofs.FlatFrontierFixedErrors
public import QS.Proofs.FlatFrontierPhaseGeometry
public import QS.Proofs.ZeroJoinFixedModes
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesModes
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Projection of the physical meridian identities. An invariant real
coefficient acts by pointwise multiplication. P becomes a scaled m derivative
plus the azimuthal frequency, and X is the chart derivative. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FrontierStrip FlatCollar Meridian Meridian.Fixed
open scoped ContDiff

abbrev Scalar := E3 → ℝ

noncomputable def value (d : FlatCollar) (g : Scalar) : Field := fun y => g (d.base y)
noncomputable def scale (d : FlatCollar) : Field := fun y => d.scaleT y
noncomputable def D (n : ℤ) : Field := fun _ => Complex.I * n
noncomputable def rot (d : FlatCollar) (n : ℤ) : Field := value d d.frame.pitch * D n
noncomputable def adv (d : FlatCollar) (n : ℤ) (f : Field) : Field :=
  (scale d)⁻¹ * dm f + rot d n * f

structure Invariant (d : FlatCollar) (g : Scalar) : Prop where
  smooth : ContDiffOn ℝ ∞ g d.regularSet
  inv : ∀ x ∈ d.regularSet, ∀ φ, g (rotatePoint d.o d.e φ x) = g x

structure Projects (d : FlatCollar) (n : ℤ) (g : Scalar) (f : Field) : Prop where
  smooth : ContDiffOn ℝ ∞ g d.regularSet
  proj : Near (d.fieldMode g n) f

variable {d : FlatCollar} {n : ℤ} {ε : ℝ} {a b g j : Scalar} {f k : Field}

theorem box_of (hv : d.Valid) (hle : ε ≤ d.ε) {ψ} (h : ψ ∈ Icc 0 ε) :
    ψ ∈ Icc (-d.ε) d.ε := ⟨(neg_nonpos.mpr hv.width.le).trans h.1,h.2.trans hle⟩

theorem base_mem (hv : d.Valid) {y : Plane} (hy : y.1 ∈ Icc (-d.ε) d.ε) :
    d.base y ∈ d.regularSet := hv.regular_chart (y := (y.1,y.2,0)) ⟨hy,trivial⟩

theorem reg_scale (hv : d.Valid) (hε : 0 < ε) (hle : ε ≤ d.ε) :
    SmoothPeriod ε d.L (scale d) := (scale_period hv hε hle).complex

theorem scale_ne (hv : d.Valid) (hle : ε ≤ d.ε) {y : Plane} (h : y.1 ∈ Icc 0 ε) :
    scale d y ≠ 0 := Complex.ofReal_ne_zero.mpr (hv.scaleT_ne (box_of hv hle h))

theorem reg_value (hv : d.Valid) (hle : ε ≤ d.ε) (hg : ContDiffOn ℝ ∞ g d.regularSet) :
    SmoothPeriod ε d.L (value d g) := (over_base hv hle hg).complex

theorem reg_rot (hv : d.Valid) (hle : ε ≤ d.ε) (n : ℤ) :
    SmoothPeriod ε d.L (rot d n) :=
  (reg_value hv hle hv.regular.smooth_omega).mul (SmoothPeriod.const _)

theorem reg_adv (hv : d.Valid) (hε : 0 < ε) (hle : ε ≤ d.ε) (n : ℤ)
    (hf : SmoothPeriod ε d.L f) : SmoothPeriod ε d.L (adv d n f) :=
  (((reg_scale hv hε hle).inv (fun _ => scale_ne hv hle)).mul
    (md.regular hε hf)).add ((reg_rot hv hle n).mul hf)

theorem base_coeff (hv : d.Valid) {y : Plane} (hy : y.1 ∈ Icc (-d.ε) d.ε) :
    d.fieldMode g n y = coeff d.frame n 1 g (d.base y) := by
  simp only [coeff,inv_one,one_smul,mode,fieldMode,modesOf]
  congr 1
  funext φ
  rw [hv.rotation _ hy]
  rfl

theorem local_coeff (hv : d.Valid) {y : Plane} (hy : y.1 ∈ Ioo (-d.ε) d.ε) :
    d.fieldMode g n =ᶠ[𝓝 y] fun z => coeff d.frame n 1 g (d.base z) := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy)] with z hz
  exact base_coeff hv (Ioo_subset_Icc_self hz)

theorem field_period (hv : d.Valid) (hle : ε ≤ d.ε) (hg : ContDiffOn ℝ ∞ g d.regularSet)
    (n : ℤ) : SmoothPeriod ε d.L (d.fieldMode g n) := by
  have hc := over_base hv hle (smooth_coeff hv.regular hg n 1)
  refine ⟨?_,fun y hy => ?_⟩
  · intro y hy
    refine modes_smooth (η := ε) ?_ n y hy
    intro z hz
    have hm : z ∈ d.box := ⟨box_of hv hle hz.1,trivial⟩
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((hg.contDiffAt (hv.regular.isOpen.mem_nhds (hv.regular_chart hm))).comp z (hv.chart _ hm).1)
  · rw [base_coeff hv (box_of hv hle (by simpa using hy)), base_coeff hv (box_of hv hle hy)]
    exact hc.step y hy

theorem projects (hg : ContDiffOn ℝ ∞ g d.regularSet) (n : ℤ) :
    Projects d n g (d.fieldMode g n) :=
  ⟨hg, Eventually.of_forall fun _ _ => rfl⟩

theorem Projects.congr (hg : Projects d n g f) (hv : d.Valid)
    (hj : ContDiffOn ℝ ∞ j d.regularSet) (he : EqOn j g d.regularSet) :
    Projects d n j f := by
  refine ⟨hj,Near.trans ?_ hg.proj⟩
  filter_upwards [Ioc_mem_nhdsGT hv.width] with ψ hψ
  intro m
  have hy := box_of hv le_rfl (show ψ ∈ Icc 0 d.ε from ⟨hψ.1.le,hψ.2⟩)
  rw [base_coeff hv hy,base_coeff hv hy]
  exact coeff_congr hv.regular (base_mem hv hy) he

theorem Projects.add (hg : Projects d n g f) (hv : d.Valid) (hj : Projects d n j k) :
    Projects d n (fun x => g x + j x) (f+k) := by
  refine ⟨hg.smooth.add hj.smooth,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hv.width,hg.proj,hj.proj] with ψ hψ h₁ h₂
  intro m
  have hy := box_of hv le_rfl (show ψ ∈ Icc 0 d.ε from ⟨hψ.1.le,hψ.2⟩)
  rw [Pi.add_apply,← h₁ m,← h₂ m,base_coeff hv hy,base_coeff hv hy,base_coeff hv hy]
  exact coeff_add hv.regular (base_mem hv hy) hg.smooth hj.smooth

theorem Projects.mul (hg : Projects d n g f) (hv : d.Valid) (ha : Invariant d a) :
    Projects d n (fun x => a x * g x) (value d a * f) := by
  refine ⟨ha.smooth.mul hg.smooth,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hv.width,hg.proj] with ψ hψ h₁
  intro m
  have hy := box_of hv le_rfl (show ψ ∈ Icc 0 d.ε from ⟨hψ.1.le,hψ.2⟩)
  rw [Pi.mul_apply,← h₁ m,base_coeff hv hy,base_coeff hv hy]
  exact coeff_mul (ha.inv _ (base_mem hv hy))

theorem Projects.neg (hg : Projects d n g f) (hv : d.Valid) :
    Projects d n (fun x => -g x) (-f) := by
  have h := hg.mul hv (a := fun _ => -1) ⟨contDiffOn_const,fun _ _ _ => rfl⟩
  have he : value d (fun _ => -1) * f = -f := by ext z; simp [value]
  rwa [he,show (fun x => -1 * g x) = (fun x => -g x) by simp] at h

theorem Projects.sub (hg : Projects d n g f) (hv : d.Valid) (hj : Projects d n j k) :
    Projects d n (fun x => g x - j x) (f-k) := by
  simpa only [sub_eq_add_neg] using hg.add hv (hj.neg hv)

theorem Projects.R (hg : Projects d n g f) (hv : d.Valid) (hn : n ≠ 0) :
    Projects d n (along d.frame.R g) (D n * f) := by
  refine ⟨hv.regular.smooth_along d.frame.smooth_R.contDiffOn hg.smooth,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hv.width,hg.proj] with ψ hψ h₁
  intro m
  have hy := box_of hv le_rfl (show ψ ∈ Icc 0 d.ε from ⟨hψ.1.le,hψ.2⟩)
  rw [Pi.mul_apply,← h₁ m,base_coeff hv hy,base_coeff hv hy]
  exact coeff_R hv.regular hg.smooth (base_mem hv hy) hn

theorem Projects.X (hg : Projects d n g f) (hv : d.Valid) :
    Projects d n (along d.frame.X g) (chartX f) := by
  refine ⟨hv.regular.smooth_along hv.regular.smooth_X hg.smooth,Near.trans ?_ hg.proj.x⟩
  filter_upwards [Ioo_mem_nhdsGT hv.width] with ψ hψ
  intro m
  have hy : (ψ,m).1 ∈ Ioo (-d.ε) d.ε :=
    ⟨(neg_neg_of_pos hv.width).trans hψ.1,hψ.2⟩
  have hx := base_mem hv (Ioo_subset_Icc_self hy)
  have hc := (hv.regular.diff (smooth_coeff hv.regular hg.smooth n 1) hx).hasFDerivAt
  have hd := hc.comp_hasDerivAt ψ (hv.radial_deriv (m := m) (φ := 0) (Ioo_subset_Icc_self hy))
  have ht : Tendsto (fun z : ℝ => (z,m)) (𝓝 ψ) (𝓝 (ψ,m)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have he := (local_coeff (g := g) (n := n) hv hy).comp_tendsto ht
  rw [base_coeff hv (Ioo_subset_Icc_self hy),← coeff_dir hv.regular hg.smooth hx
    (hv.regular.equiv_X hx)]
  exact (hd.congr_of_eventuallyEq he).deriv.symm

theorem Projects.T (hg : Projects d n g f) (hv : d.Valid) :
    Projects d n (along d.frame.T g) ((scale d)⁻¹ * dm f) := by
  refine ⟨hv.regular.smooth_along hv.regular.smooth_T hg.smooth,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hv.width,hg.proj.m] with ψ hψ hm
  intro m
  have hy : (ψ,m).1 ∈ Icc (-d.ε) d.ε :=
    box_of hv le_rfl (show ψ ∈ Icc 0 d.ε from ⟨hψ.1.le,hψ.2⟩)
  have hx := base_mem hv hy
  have hc := (hv.regular.diff (smooth_coeff hv.regular hg.smooth n 1) hx).hasFDerivAt
  have hd := hc.comp_hasDerivAt m (hv.tangent (m := m) (φ := 0) hy)
  have he : dm (d.fieldMode g n) (ψ,m) = scale d (ψ,m) *
      coeff d.frame n 1 (along d.frame.T g) (d.base (ψ,m)) := by
    have hh : HasDerivAt (fun m => d.fieldMode g n (ψ,m))
        (fderiv ℝ (coeff d.frame n 1 g) (d.base (ψ,m))
          (d.scaleT (ψ,m) • d.frame.T (d.base (ψ,m)))) m :=
      hd.congr_of_eventuallyEq (Eventually.of_forall fun t => base_coeff hv hy)
    rw [← coeff_dir hv.regular hg.smooth hx (hv.regular.equiv_T hx)]
    simpa only [map_smul,Complex.real_smul,dm,scale,dir] using hh.deriv
  rw [base_coeff hv hy,Pi.mul_apply,Pi.inv_apply,← hm m, he,inv_mul_cancel_left₀
    (scale_ne hv le_rfl (y := (ψ,m)) ⟨hψ.1.le,hψ.2⟩)]

theorem Projects.P (hg : Projects d n g f) (hv : d.Valid) (hn : n ≠ 0) :
    Projects d n (along d.frame.P g) (adv d n f) := by
  have hω : Invariant d d.frame.pitch :=
    ⟨hv.regular.smooth_omega,fun _ => hv.regular.inv_pitch⟩
  have h := (hg.T hv).add hv ((hg.R hv hn).mul hv hω)
  rw [← mul_assoc] at h
  exact h.congr hv (hv.regular.smooth_along hv.regular.smooth_P hg.smooth)
    (fun x _ => along_P _ _ _)

theorem chain_iff (hv : d.Valid) (hε : 0 < ε) (hle : ε ≤ d.ε)
    (hf : SmoothPeriod ε d.L f) (hk : SmoothPeriod ε d.L k) (he : Near k (adv d n f))
    {U : Field → Prop} (hu : Linear ε d.L U) (hf' : U f) : U (dm f) ↔ U k := by
  have hr := hu.mul (reg_rot hv hle n) hf'
  have ha := reg_scale hv hε hle
  constructor
  · intro hm
    exact hu.replace (hu.add (hu.mul (ha.inv (fun _ => scale_ne hv hle)) hm) hr) hk he
  · intro h
    refine hu.replace (hu.mul ha (hu.sub h hr)) (md.regular hε hf) ?_
    filter_upwards [he,Ioc_mem_nhdsGT hε] with ψ he hψ
    intro m
    simp only [Pi.mul_apply,Pi.sub_apply,he m,adv,Pi.add_apply,Pi.inv_apply,
      add_sub_cancel_right,mul_inv_cancel_left₀ (scale_ne hv hle (y := (ψ,m)) ⟨hψ.1.le,hψ.2⟩)]

end QS.FlatFixed
