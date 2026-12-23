module

public import QS.Lib.SmoothFlowBand
public import QS.Lib.ConeDisk
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # A circle flowed down to a centre fills a disk (step C6.3)

Let `W` be a smooth field with `W(f) = 1` and `W(g) = 0` on an open set,
where the sets `{a ≤ f ≤ 1}` are compact for `0 < a ≤ 1`. The backward flow
of `W` carries a circle in `{g = 0, f = 1}` to every level `0 < f ≤ 1`, and
the forward flow gives the inverse parametrization. With the hypotheses of
`ConeDisk` at the zeros of `f`, the circles fill a disk.
-/

namespace QS.SmoothFlow

open Set Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω S C : Set E} {W : E → E} {f g : E → ℝ} {x : E}

omit [FiniteDimensional ℝ E] in
private theorem smooth_one (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ W Ω) :
    ∀ x ∈ Ω, ContDiffAt ℝ 1 W x :=
  fun _ hx => (hw.contDiffAt (ho.mem_nhds hx)).of_le (by simp)

/-- Joint continuity, with nonnegative time allowed to tend to zero. -/
public theorem continuousWithinAt_timeMap (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ W Ω)
    {A : Type*} [TopologicalSpace A] {u : A → ℝ} {v : A → E} {a : A} {P : Set A}
    (ha : a ∈ P) (hu : ContinuousWithinAt u P a) (hv : ContinuousWithinAt v P a)
    (ht : ∀ z ∈ P, 0 ≤ u z) {γ : ℝ → E} (hγ : IsSolIcc W Ω (u a) γ) (h0 : γ 0 = v a) :
    ContinuousWithinAt (fun z => timeMap W Ω (u z) (v z)) P a := by
  obtain ⟨N,hN,δ,hδ,φ,hφs,hφ⟩ := flow_smooth ho hw (ht a ha) hγ h0
  have hn : Ioo (-δ) (u a + δ) ∈ 𝓝 (u a) := Ioo_mem_nhds (by linarith [ht a ha]) (by linarith)
  have hc : ContinuousAt φ (u a,v a) :=
    hφs.continuousOn.continuousAt (prod_mem_nhds hn hN)
  have he : ∀ᶠ z in 𝓝[P] a, timeMap W Ω (u z) (v z) = φ (u z,v z) := by
    filter_upwards [self_mem_nhdsWithin,hu.preimage_mem_nhdsWithin hn,
      hv.preimage_mem_nhdsWithin hN] with z hz hzu hzv
    refine timeMap_eq (γ := fun t => φ (t,v z)) (smooth_one ho hw) ?_ (ht z hz) (hφ _ hzv).1
    intro t ht
    obtain ⟨hm,hd⟩ := (hφ _ hzv).2 t ⟨by linarith [ht.1],ht.2.trans_lt hzu.2⟩
    exact ⟨hd.hasDerivWithinAt,hm⟩
  have hc' : ContinuousWithinAt (fun z => φ (u z, v z)) P a :=
    hc.tendsto.comp (hu.tendsto.prodMk_nhds hv.tendsto)
  exact hc'.congr_of_eventuallyEq he (he.self_of_nhdsWithin ha)

/-- Regular part of the radial structure. The exceptional set need not
have any differentiability for the radial variable. -/
public structure Radial (Ω : Set E) (W : E → E) (f g : E → ℝ) : Prop where
  isOpen : IsOpen Ω
  smooth : ContDiffOn ℝ ∞ W Ω
  diff : ∀ z ∈ Ω, DifferentiableAt ℝ f z
  diff_g : ∀ z ∈ Ω, DifferentiableAt ℝ g z
  radial : ∀ z ∈ Ω, fderiv ℝ f z (W z) = 1
  const : ∀ z ∈ Ω, fderiv ℝ g z (W z) = 0
  compact : ∀ a ∈ Ioc (0 : ℝ) 1, IsCompact {z | z ∈ Ω ∧ a ≤ f z ∧ f z ≤ 1}

omit [FiniteDimensional ℝ E] in
private theorem flow_end {T : ℝ} {γ : ℝ → E}
    (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ W Ω)
    (hf : ∀ z ∈ Ω, DifferentiableAt ℝ f z) (hg : ∀ z ∈ Ω, DifferentiableAt ℝ g z)
    (hr : ∀ z ∈ Ω, fderiv ℝ f z (W z) = 1)
    (hc : ∀ z ∈ Ω, fderiv ℝ g z (W z) = 0)
    (hγ : IsSolIcc W Ω T γ) (h0 : γ 0 = x) (ht : 0 ≤ T) :
    let y := timeMap W Ω T x
    y ∈ Ω ∧ f y = f x + T ∧ g y = g x ∧ timeMap (-W) Ω T y = x := by
  have hT := right_mem_Icc.mpr ht
  have hf' := hγ.first_integral (fun z hz => (hf z hz).hasFDerivAt) hr T hT
  have hg' := hγ.first_integral (f := fun z => f z + g z)
    (fun z hz => (hf z hz).hasFDerivAt.add (hg z hz).hasFDerivAt)
    (fun z hz => by rw [add_apply, hr z hz, hc z hz, add_zero]) T hT
  dsimp only at hg' ⊢
  rw [timeMap_eq (smooth_one ho hw) hγ ht h0]
  rw [h0] at hf' hg'
  refine ⟨(hγ T hT).2,hf',by linarith,?_⟩
  rw [timeMap_eq (W := -W) (x := γ T) (smooth_one ho hw.neg) hγ.reverse ht (by simp), sub_self, h0]

namespace Radial

variable (R : Radial Ω W f g)

include R

private theorem up (hx : x ∈ Ω) (hx' : f x ∈ Ioc (0 : ℝ) 1) :
    ∃ γ, γ 0 = x ∧ IsSolIcc W Ω (1 - f x) γ := by
  apply exists_solIcc_of_compact R.isOpen (smooth_one R.isOpen R.smooth)
    (fun z hz => (R.diff z hz).hasFDerivAt) R.radial hx (sub_nonneg.mpr hx'.2)
  rw [add_sub_cancel]
  exact R.compact _ hx'

private theorem down (hx : x ∈ Ω) (hx' : f x = 1) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ γ, γ 0 = x ∧ IsSolIcc (-W) Ω (1 - r) γ := by
  apply exists_solIcc_of_compact R.isOpen (smooth_one R.isOpen R.smooth.neg)
    (f := fun z => -f z) (fun z hz => (R.diff z hz).hasFDerivAt.neg)
    (fun z hz => by simp [R.radial z hz]) hx (sub_nonneg.mpr hr.2)
  convert R.compact r hr using 1
  ext z
  simp only [mem_ofPred_eq,hx',neg_le_neg_iff]
  constructor <;> rintro ⟨hz,h1,h2⟩ <;> exact ⟨hz,by linarith,by linarith⟩

private theorem up_end (hx : x ∈ Ω) (hx' : f x ∈ Ioc (0 : ℝ) 1) :
    let y := timeMap W Ω (1 - f x) x
    y ∈ Ω ∧ f y = 1 ∧ g y = g x ∧ timeMap (-W) Ω (1 - f x) y = x := by
  obtain ⟨γ,h0,hγ⟩ := R.up hx hx'
  simpa only [add_sub_cancel] using flow_end R.isOpen R.smooth R.diff R.diff_g R.radial R.const
    hγ h0 (sub_nonneg.mpr hx'.2)

private theorem down_end (hx : x ∈ Ω) (hx' : f x = 1) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    let y := timeMap (-W) Ω (1 - r) x
    y ∈ Ω ∧ f y = r ∧ g y = g x ∧ timeMap W Ω (1 - r) y = x := by
  obtain ⟨γ,h0,hγ⟩ := R.down hx hx' hr
  obtain ⟨hm,hf,hg,he⟩ := flow_end (W := -W) (f := fun z => -f z) R.isOpen R.smooth.neg
    (fun z hz => (R.diff z hz).neg) R.diff_g
    (fun z hz => by simp [fderiv_fun_neg,R.radial z hz]) (fun z hz => by simp [R.const z hz])
    hγ h0 (sub_nonneg.mpr hr.2)
  rw [neg_neg] at he
  exact ⟨hm,by linarith,hg,he⟩

/-- A relatively open circle in the top level, transported to all
positive levels and completed at the center, gives a disk. -/
public theorem disk (hk : IsCompact S) (hf : ContinuousOn f S)
    (hd : IsDiscrete {x | x ∈ S ∧ f x = 0})
    (hp : ∀ x ∈ S, f x = 0 → ∃ V ∈ 𝓝[S] x, V ⊆ S ∧ IsPreconnected (V \ {x}))
    (hS : ∀ z ∈ Ω, z ∈ S ↔ g z = 0 ∧ f z ∈ Ioc (0 : ℝ) 1)
    (e : Circle ≃ₜ C) (hC : C ⊆ {z | z ∈ Ω ∧ g z = 0 ∧ f z = 1})
    (hc : ∀ z ∈ C, C ∈ 𝓝[{z | z ∈ Ω ∧ g z = 0 ∧ f z = 1}] z) :
    ∃ D ⊆ S, Nonempty (Metric.closedBall (0 : ℂ) 1 ≃ₜ D) ∧ ∀ z ∈ D, D ∈ 𝓝[S] z := by
  let X (z : ℝ × Circle) := timeMap (-W) Ω (1 - z.1) (e z.2).val
  let Y (x : E) := timeMap W Ω (1 - f x) x
  have he (z) (hz : z ∈ ConeDisk.annulus) :
      X z ∈ Ω ∧ f (X z) = z.1 ∧ X z ∈ S ∧ Y (X z) = (e z.2).val := by
    obtain ⟨hm,hg,ht⟩ := hC (e z.2).property
    obtain ⟨hm',hf',hg',hinv⟩ := R.down_end hm ht hz.1
    change f (X z) = z.1 at hf'
    refine ⟨hm',hf',(hS _ hm').mpr ⟨hg'.trans hg,hf'.symm ▸ hz.1⟩,?_⟩
    unfold Y
    rw [hf']
    exact hinv
  refine ConeDisk.exists_disk (X := X) hk hf hd ?_ (fun z hz => (he z hz).2.2.1)
    ?_ (fun z hz => (he z hz).2.1) ?_ hp
  · intro z hz
    obtain ⟨hm,_,ht⟩ := hC (e z.2).property
    obtain ⟨γ,h0,hγ⟩ := R.down hm ht hz.1
    exact continuousWithinAt_timeMap R.isOpen R.smooth.neg (u := fun q => 1 - q.1)
      (v := fun q => (e q.2).val) hz (by fun_prop) (by fun_prop)
      (fun q hq => sub_nonneg.mpr hq.1.2) hγ h0
  · intro z hz u hu heq
    refine Prod.ext (((he z hz).2.1.symm.trans (congrArg f heq)).trans (he u hu).2.1)
      (e.injective (Subtype.ext ?_))
    exact ((he z hz).2.2.2.symm.trans (congrArg Y heq)).trans (he u hu).2.2.2
  · rintro _ ⟨z,hz,rfl⟩
    let P := S ∩ Ω
    have hm (x) (hx : x ∈ P) : g x = 0 ∧ f x ∈ Ioc (0 : ℝ) 1 := (hS _ hx.2).mp hx.1
    have hP : X z ∈ P := ⟨(he z hz).2.2.1,(he z hz).1⟩
    obtain ⟨γ,h0,hγ⟩ := R.up hP.2 (hm _ hP).2
    have hy : ContinuousWithinAt Y P (X z) :=
      continuousWithinAt_timeMap R.isOpen R.smooth (u := fun x => 1 - f x)
        (v := id) hP (continuousWithinAt_const.sub ((hf _ hP.1).mono inter_subset_left))
        continuousWithinAt_id (fun _ hx => sub_nonneg.mpr (hm _ hx).2.2) hγ h0
    have htop : MapsTo Y P {x | x ∈ Ω ∧ g x = 0 ∧ f x = 1} := by
      intro x hx
      obtain ⟨hy,hf',hg,-⟩ := R.up_end hx.2 (hm _ hx).2
      exact ⟨hy,hg.trans (hm _ hx).1,hf'⟩
    have hmem : Y ⁻¹' C ∈ 𝓝[P] X z := hy.tendsto_nhdsWithin htop
      (hc _ (by rw [(he z hz).2.2.2]; exact (e z.2).property))
    rw [show 𝓝[S] X z = 𝓝[P] X z from nhdsWithin_restrict S hP.2 R.isOpen]
    filter_upwards [hmem,self_mem_nhdsWithin] with x hx hxp
    refine ⟨(f x,e.symm ⟨Y x,hx⟩),⟨(hm _ hxp).2,trivial⟩,?_⟩
    simp only [X,e.apply_symm_apply]
    exact (R.up_end hxp.2 (hm _ hxp).2).2.2.2

end Radial
end QS.SmoothFlow
