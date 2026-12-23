module

public import QS.Lib.RankGaugeInput
public import QS.Lib.RankGaugeNormal
import QS.Proofs.PrimitiveRankSignature
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.SingularDefectNilpotent
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Restricting the Hessian to an arbitrary transverse section preserves its rank.
Normalize the resulting disk while preserving the abscissa and the signed density. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Filter Topology PrimitiveRank
open scoped ContDiff

noncomputable section

variable {i : Input} (R : Product i)

theorem divide_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (h : HasFDerivAt f L x) (v : ℝ) :
    HasFDerivAt (fun y => f y / v) (v⁻¹ • L) x := by
  simp_rw [div_eq_inv_mul]
  exact h.const_mul _

namespace Product

theorem critical : fderiv ℝ R.height 0 = 0 := by
  have hd : DifferentiableAt ℝ i.Ψ (R.sec 0) :=
    primitive_differentiableAt i.fill i.core (R.mem origin 0)
  have he : HasFDerivAt R.height _ 0 :=
    divide_const (((hd.hasFDerivAt.comp 0 R.sec_smooth.diff.hasFDerivAt).sub_const i.Ψ₀).const_mul
      i.ε) i.A₀
  rw [he.fderiv,R.base,i.core.critical _ R.core]
  simp

theorem regular {z : Plane} (hz : z ∈ orbitDisk) (hn : z ≠ 0)
    (hd : DifferentiableAt ℝ R.height z) :
    0 < R.height z ∧ fderiv ℝ R.height z ≠ 0 := by
  obtain ⟨hp,hr⟩ := R.strict (0,z) hz hn
  refine ⟨div_pos hp i.ap,?_⟩
  have hf := (i.signed_smooth.contDiffAt (i.eqm.isOpen.mem_nhds (R.mem hz 0))).differentiableAt
    (by simp)
  have he : (i.signed ∘ R.W) =ᶠ[𝓝 ((0,z) : Cover)] (fun u => i.A₀ * R.height u) ∘ Prod.snd :=
    eventually_of_mem (isOpen_solidCover.mem_nhds (show ((0,z) : Cover) ∈ solidCover from hz))
      fun _ h => R.signed_eq h _
  have h := R.invariant_regular (u := (0,z)) hz hf hr he (hd.const_mul i.A₀)
  intro hh
  apply h
  change fderiv ℝ (fun u => i.A₀ * R.height u) z = 0
  rw [(hd.hasFDerivAt.const_mul i.A₀).fderiv, hh, smul_zero]

variable {T : Plane → Plane}

theorem section_span (ht : Smooth T) (ht0 : T 0 = 0) (hj : jac T 0 ≠ 0)
    (w : E3) :
    ∃ (l : ℝ) (v : Plane), w = l • i.K R.x + fderiv ℝ (R.sec ∘ T) 0 v := by
  have hi := det_inj (L := fderiv ℝ T 0) hj
  have hs : Function.Surjective (fderiv ℝ T 0).toLinearMap :=
    LinearMap.surjective_of_injective hi
  obtain ⟨⟨l,z⟩,rfl⟩ := (R.prod.bijective_deriv (0,0) origin).2 w
  obtain ⟨v,hv⟩ := hs z
  change fderiv ℝ T 0 v = z at hv
  refine ⟨l,v,?_⟩
  have hsec : HasFDerivAt R.sec
      ((fderiv ℝ R.W (0,0)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) 0 :=
    ((R.ws origin 0).differentiableAt (by simp)).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right 0 0)
  have hk : fderiv ℝ R.W (0,0) (1,0) = i.K R.x :=
    (product_fderiv_time R.prod i.act origin 0).trans (congrArg i.K R.zero)
  rw [fderiv_comp 0 (show DifferentiableAt ℝ R.sec (T 0) by rw [ht0]; exact R.sec_smooth.diff)
    ht.diff, ht0, hsec.fderiv,ContinuousLinearMap.comp_apply, hv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,← hk,← map_smul,← map_add]
  simp

theorem section_second (ht : Smooth T) (ht0 : T 0 = 0) (u v : Plane) :
    part u (part v (R.height ∘ T)) 0 = i.ε / i.A₀ *
      inner ℝ (fderiv ℝ (R.sec ∘ T) 0 v)
        (primitiveHessian i.Ψ R.x (fderiv ℝ (R.sec ∘ T) 0 u)) := by
  have hs := R.sec_smooth.comp ht ht0
  have h0 : (R.sec ∘ T) 0 = R.x := by simp [ht0,R.base]
  have hU := core_subset i.fill R.core
  let f := fun x => i.Ψ x - i.Ψ₀
  have hf : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f ((R.sec ∘ T) z) := by
    have h := hs.zero.continuousAt.tendsto
    rw [h0] at h
    filter_upwards [h.eventually (i.eqm.isOpen.eventually_mem hU)] with z hz
    exact (primitive_contDiffAt i.fill i.core hz).sub contDiffAt_const
  have hd : fderiv ℝ f = fderiv ℝ i.Ψ := funext fun _ => fderiv_sub_const _
  have hc : fderiv ℝ f ((R.sec ∘ T) 0) = 0 := by rw [h0,hd,i.core.critical _ R.core]
  have he : R.height ∘ T = fun z => i.ε / i.A₀ * f ((R.sec ∘ T) z) := by
    funext z
    simp only [height, Input.signed, Function.comp_def,f]
    ring
  rw [he,second_comp hf hs hc,hd,h0,inner_hessian (primitive_gradient_differentiableAt
    i.fill i.core hU) (primitive_fderiv_differentiableAt i.fill i.core hU)]

/-- The action tangent lies in the Hessian kernel. The two section derivatives
span a complement, so compression to this section still has rank one. -/
theorem pivot (ht : Smooth T) (ht0 : T 0 = 0) (hj : jac T 0 ≠ 0) :
    Pivot (R.height ∘ T) := by
  let L := fderiv ℝ (R.sec ∘ T) 0
  let Q := primitiveHessian i.Ψ R.x
  have he (u v : Plane) : part u (part v (R.height ∘ T)) 0 =
      i.ε / i.A₀ * inner ℝ (L v) (Q (L u)) := R.section_second ht ht0 _ _
  have hn (u : Plane) : 0 ≤ part u (part u (R.height ∘ T)) 0 := by
    rw [he,div_mul_eq_mul_div]
    exact div_nonneg (i.sig.semidefinite R.x R.core _) i.ap.le
  have hz (u : Plane) (h : ¬ 0 < part u (part u (R.height ∘ T)) 0) : Q (L u) = 0 := by
    have hU := core_subset i.fill R.core
    have hg := primitive_gradient_differentiableAt i.fill i.core hU
    have hf := primitive_fderiv_differentiableAt i.fill i.core hU
    have hh := le_antisymm (le_of_not_gt h) (hn u)
    rw [he,div_mul_eq_mul_div,inner_hessian hg hf] at hh
    exact (hessian_eq_zero_iff hg hf _).2 (eq_zero_of_semidefinite
      (primitive_symm i.fill i.core hU) (fun v => by
        rw [← inner_hessian hg hf]; exact i.sig.semidefinite _ R.core v)
      ((div_eq_zero_iff.mp hh).resolve_right i.ap.ne') i.ep)
  refine ⟨hn X,hn Y,?_,?_⟩
  · by_contra! h
    have hx := hz X (not_lt.mpr h.1)
    have hy := hz Y (not_lt.mpr h.2)
    have hk : Q (i.K R.x) = 0 := i.sig.tangent _ R.core
    have hzero : LinearMap.range Q.toLinearMap = ⊥ := by
      rw [LinearMap.range_eq_bot]
      apply LinearMap.ext
      intro w
      obtain ⟨l,v,hw⟩ := R.section_span ht ht0 hj w
      change Q w = 0
      change w = _ + L v at hw
      rw [hw,lin L v]
      simp [hx,hy,hk]
    have hh : Module.finrank ℝ (LinearMap.range Q.toLinearMap) = 1 := i.sig.rank _ R.core
    rw [hzero,finrank_bot] at hh
    contradiction
  · obtain ⟨v,hv⟩ := SingularDefect.exists_rank_one (H := Q) (i.sig.rank _ R.core).le
    obtain ⟨a,ha⟩ := hv (L X)
    obtain ⟨b,hb⟩ := hv (L Y)
    have hsym : inner ℝ (L Y) (Q (L X)) = inner ℝ (L X) (Q (L Y)) :=
      i.sig.symmetric _ R.core _ _
    rw [he,he,he,pow_two]
    conv_rhs => rhs; rw [hsym]
    simp only [ha,hb,real_inner_smul_right]
    ring

end Product

/-- Coordinates on the given quotient after the vertical gauge and the signed similarity.
The determinant is allowed either sign relative to the initial section. -/
structure Plan (R : Product i) where
  d : ℝ
  T : Plane → Plane
  pos : 0 < d
  smooth : Smooth T
  zero : T 0 = 0
  strength : ∀ᶠ z in 𝓝 0, R.abscissa (T z) = z.1
  area : ∀ᶠ z in 𝓝 0, d^2 * R.density (T z) * jac T z = 1
  normal : Gauged (fun z => d * R.height (T z))

theorem plan_exists : Nonempty (Plan R) := by
  obtain ⟨T,ht,h0,he⟩ := area_coordinates R.abscissa_smooth R.abscissa_zero
    R.abscissa_regular R.density_smooth R.density_ne
  have hh : jac T 0 ≠ 0 :=
    right_ne_zero_of_mul (show R.density (T 0) * jac T 0 ≠ 0 by rw [he.self_of_nhds.2]; norm_num)
  have hs := R.height_smooth.comp ht h0
  have hp : ∀ᶠ z in 𝓝 0, 0 ≤ (R.height ∘ T) z := (ht.tend h0).eventually R.height_nn
  have hz : (R.height ∘ T) 0 = 0 := by simp [h0,R.height_zero]
  have hc : fderiv ℝ (R.height ∘ T) 0 = 0 := by
    rw [fderiv_comp 0 (by rw [h0]; exact R.height_smooth.diff) ht.diff,h0,R.critical]
    simp
  obtain ⟨d,s,hd,hss,hs0,hg⟩ := normalize hs hp hz hc (R.pivot ht h0 hh)
  let V := change (d^2)⁻¹ s
  have hv := change_smooth hss (d^2)⁻¹
  have hv0 : V 0 = 0 := change_zero hs0 _
  have hlim : Tendsto V (𝓝 0) (𝓝 0) := hv.tend hv0
  refine ⟨⟨d,T ∘ V,hd,ht.comp hv hv0,by rw [Function.comp_apply,hv0,h0],
    (hlim.eventually he).mono (fun _ h => h.1),?_,hg⟩⟩
  filter_upwards [hv,hlim.eventually ht,hlim.eventually he,change_jac hss (d^2)⁻¹]
    with z hz h h1 h2
  rw [jac_comp (h.differentiableAt (by simp)) (hz.differentiableAt (by simp))]
  change d^2 * R.density (T (V z)) * (jac T (V z) * jac V z) = 1
  change jac V z = _ at h2
  rw [h2,← mul_assoc, mul_assoc (d^2),h1.2,mul_one,mul_inv_cancel₀ (pow_ne_zero 2 hd.ne')]

end
end QS.RankDisk.Gauge
