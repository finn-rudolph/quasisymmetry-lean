module

public import QS.Proofs.FlatFrontierFixedNormal
public import QS.Proofs.FlatFrontierFixedWord
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import QS.Proofs.FlatFrontierEstimatesInterpolate
import QS.Proofs.FlatFrontierModeLocal
import QS.Proofs.FlatFrontierPhaseSource
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Fixed modes on active levels. Products of two quantities controlled by `FlatFrontierEstimates`
with exponent 1 - δ/2 pay for all derivatives of the product in the budget. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε δ : ℝ} {n : ℤ} {P : Budget}

noncomputable def linearCost (d : FlatCollar) (δ : ℝ) : Budget :=
  fun ψ K => K = d.F ψ ^ (1 - δ/2)

include hv

theorem product_cost {f g : Field} (hp : Pays d δ P)
    (hf : Est (cut (linearCost d δ) d.active) f)
    (hg : Est (linearCost d δ) g) : Est (cut P d.active) (f*g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨C*B,mul_pos hC hB,?_⟩
  filter_upwards [hp.floor,hf,hg,Ioc_mem_nhdsGT hv.width] with ψ he h₁ h₂ hψ
  intro K hK m
  have hn := d.F_nonneg_of_valid hv ψ hψ
  have h₃ := h₁ _ ⟨rfl,hK.2⟩ m
  have h₄ := h₂ _ rfl m
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul h₃ h₄ (norm_nonneg _) ((norm_nonneg _).trans h₃)).trans ?_
  rw [mul_mul_mul_comm C _ B,← Real.rpow_add_of_nonneg hn (by linarith [hp.delta.2])
    (by linarith [hp.delta.2]),show 1-δ/2+(1-δ/2) = 2-δ by ring]
  exact mul_le_mul_of_nonneg_left (he K hK.1) (mul_pos hC hB).le

theorem small_u (hV : d.VectorBound 1 d.departure) :
    d.ScalarBound 1 (d.frame.u d.departure) := by
  refine physical_bound hv hv.width le_rfl (at_slab hv
    (hv.regular.smooth_u (smooth_v hv))) ?_
  let c (x) := (d.frame.ρ x)⁻¹ • d.frame.E x
  have hc : ContDiffOn ℝ ∞ c d.regularSet :=
    (hv.regular.smooth_rho.inv (fun _ hx => (hv.regular.rho_pos hx).ne')).smul hv.regular.smooth_E
  refine (hV.small hv).scale hv hv.width le_rfl
    (fun x hx => (at_slab hv hc x hx).continuousAt) (fun x _ => ?_)
  rw [show d.frame.u d.departure x = inner ℝ (c x) (d.departure x) by
    rw [real_inner_comm]; simp only [c,real_inner_smul_right,Meridian.u,div_eq_inv_mul]]
  exact norm_inner_le_norm _ _

omit hv in
theorem cost_mode {a : Modes} {S : Set Modes} (h : d.ModeBound 1 S)
    (ha : a ∈ S) (hn : n ≠ 0) (hδ : δ ∈ Ioo (0:ℝ) (1/2)) :
    Error (linearCost d δ) (a n) := by
  intro w
  induction w generalizing a S with
  | nil =>
    obtain ⟨C,hC,b,hb,hb'⟩ := h.2 0 0 (δ/2) (by linarith [hδ.1]) (by linarith [hδ.2])
      (by linarith [hδ.2])
    refine ⟨C,hC,?_⟩
    filter_upwards [Ioc_mem_nhdsGT hb.1] with ψ hψ
    rintro K rfl m
    simpa only [jet,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      hb' ψ hψ a ha n hn (ψ,m) ⟨hψ.1.le,le_rfl⟩ 0 le_rfl
  | cons b w ih =>
    cases b
    · obtain ⟨_,hT,_,hb,he⟩ := Pays.diff hn h ha xd
      exact (ih hT hb).replace (he.jet_eq w)
    · obtain ⟨_,hT,_,hb,he⟩ := Pays.diff hn h ha md
      exact (ih hT hb).replace (he.jet_eq w)

/- Restricting to the base azimuth and sampling any ordered coordinate
derivatives costs at most the norm of the full iterated derivative. -/
omit hv in
private theorem base_jet {a : Signal} {y : Plane} (w : List Bool)
    (ha : ContDiffAt ℝ ∞ a (y.1,y.2,0)) :
    ‖jet w (fun z => a (z.1,z.2,0)) y‖ ≤ ‖iteratedFDeriv ℝ w.length a (y.1,y.2,0)‖ := by
  induction w generalizing a with
  | nil => simp only [jet,List.length_nil,norm_iteratedFDeriv_zero,le_refl]
  | cons b w ih =>
    let p : Plane → ℝ × ℝ × ℝ := fun z => (z.1,z.2,0)
    have ht : Tendsto p (𝓝 y) (𝓝 (p y)) :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
    have hr := ht.eventually ((contDiffAt_infty.mp ha 1).eventually (by simp))
    have step {f : Field} (v : ℝ × ℝ × ℝ) (hv : ‖v‖ = 1)
        (he : f =ᶠ[𝓝 y] fun z => fderiv ℝ a (p z) v) :
        ‖jet w f y‖ ≤ ‖iteratedFDeriv ℝ (w.length+1) a (p y)‖ := by
      have hd : ContDiffAt ℝ ∞ (fderiv ℝ a) (p y) := ha.fderiv_right (by simp)
      rw [(jet_local w he).self_of_nhds]
      refine (ih (a := fun z => fderiv ℝ a z v) (hd.clm_apply contDiffAt_const)).trans ?_
      simpa only [hv,one_mul,norm_iteratedFDeriv_fderiv] using
        norm_iteratedFDeriv_clm_apply_const (c := v) (n := w.length) hd (by simp)
    cases b
    · refine step (f := chartX (fun z => a (p z))) (1,0,0) (by simp [Prod.norm_def]) ?_
      filter_upwards [hr] with z hz
      have h : HasDerivAt (fun t => p (t,z.2)) (1,0,0) z.1 :=
        (hasDerivAt_id' _).prodMk (hasDerivAt_const _ (z.2,(0:ℝ)))
      exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1 h).deriv
    · refine step (f := dm (fun z => a (p z))) (0,1,0) (by simp [Prod.norm_def]) ?_
      filter_upwards [hr] with z hz
      have h : HasDerivAt (fun t => p (z.1,t)) (0,1,0) z.2 :=
        (hasDerivAt_const _ z.1).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
      exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2 h).deriv

theorem cost_H (hδ : δ ∈ Ioo (0:ℝ) (1/2))
    (h : d.BoundOn 1 {(d.active ∩ Ioo 0 d.ε, fun y => (d.Hcoef (d.χ y) : ℂ))}) :
    Error (cut (linearCost d δ) d.active) (value d d.Hcoef) := by
  intro w
  let a : Signal := fun y => d.Hcoef (d.χ y)
  let p := (d.active ∩ Ioo 0 d.ε,a)
  obtain ⟨η,hη,hs⟩ := h.1
  obtain ⟨C,hC,b,hb,hb'⟩ := h.2 w.length (δ/2) (by linarith [hδ.1]) (by linarith [hδ.2])
    (by linarith [hδ.2])
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hb.1,Ioc_mem_nhdsGT hη.1,Ioo_mem_nhdsGT hv.width]
    with ψ hψ hη' hu
  rintro K ⟨rfl,hK⟩ m
  have hh := hs p rfl (ψ,m,0) ⟨⟨hη'.1.le,hη'.2⟩,trivial⟩ ⟨hK,hu⟩
  exact (base_jet (y := (ψ,m)) w hh).trans
    (hb' ψ hψ p rfl (ψ,m,0) ⟨⟨hψ.1.le,le_rfl⟩,trivial⟩ ⟨hK,hu⟩ w.length le_rfl)

end QS.FlatFixed
