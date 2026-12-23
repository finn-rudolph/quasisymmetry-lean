module

public import QS.Proofs.DefiniteChartMorse
public import QS.Defs.RankEstimates
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.DefiniteDiskScale
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Banach

/-! A transverse Morse section of the prescribed orbit product. We rescale the inverse Morse map
back to the unit disk in order to apply the Hamiltonian projection of `PrimitiveRanks` without
any changes. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open Set Filter BoozerDisk PrimitiveRank
open scoped ContDiff Topology

noncomputable section

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε : ℝ} {x : E3}
  {X : ℝ × ℝ × ℝ → E3}

theorem disc_half : disc (1/2) = orbitDisk := by
  ext z
  change (z.1 ^ 2 + z.2 ^ 2) / 2 < 1/2 ↔ z.1 ^ 2 + z.2 ^ 2 < 1
  exact div_lt_div_iff_of_pos_right (by norm_num)

theorem in_section (hX : IsOrbitProduct U Φ x X) {z : ℝ × ℝ} (hz : z ∈ orbitDisk) :
    X (0,z) ∈ U := product_mem hX (u := (0,z)) hz

theorem transverse_pos (hs : HasPrimitiveSignature Γ K Ψ 2 ε)
    (hx : x ∈ Γ) (hk : K x ≠ 0) (v : E3) (h : ∀ t : ℝ, v ≠ t • K x) :
    0 < ε * inner ℝ v (primitiveHessian Ψ x v) := by
  let k := K x
  let t := inner ℝ v k / inner ℝ k k
  have hn : inner ℝ k k ≠ 0 := fun he => hk (inner_self_eq_zero.mp he)
  have hperp : inner ℝ (v - t • k) k = 0 := by
    rw [inner_sub_left, real_inner_smul_left, show t * inner ℝ k k = inner ℝ v k from
      div_mul_cancel₀ _ hn, sub_self]
  have hpos := hs.definite rfl x hx _ hperp (sub_ne_zero.mpr (h t))
  have he : primitiveHessian Ψ x k = 0 := hs.tangent _ hx
  rw [map_sub, map_smul, he, smul_zero, sub_zero, inner_sub_left, real_inner_smul_left,
    hs.symmetric _ hx k v, he, inner_zero_right, mul_zero, sub_zero] at hpos
  exact hpos

/-- Chain rule for the Hessian at a critical image point, pulled back to the disk. -/
theorem section_jets (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hs : HasPrimitiveSignature Γ K Ψ 2 ε) (hx : x ∈ Γ) (hX : IsOrbitProduct U Φ x X) :
    let f := fun z => ε * (diskPrimitive X Ψ z - Ψ₀)
    ContDiffOn ℝ ∞ f (disc (1/2)) ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
    ∀ v : ℝ × ℝ, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 v v := by
  intro f
  rw [disc_half]
  let Y := fun z => X (0,z)
  have hY : ContDiffOn ℝ ∞ Y orbitDisk :=
    hX.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => hz)
  have hfd : ContDiffOn ℝ ∞ f orbitDisk :=
    contDiffOn_const.mul ((hC.extended.primitive.smooth.comp hY
      (fun _ hz => in_section hX hz)).sub contDiffOn_const)
  have hY0 : Y 0 = x := hX.base
  have h0 : (0 : ℝ × ℝ) ∈ orbitDisk := by simp [orbitDisk]
  have h1 : ContDiffAt ℝ ∞ Y 0 := hY.contDiffAt (isOpen_orbitDisk.mem_nhds h0)
  have h2 := h1.differentiableAt (by simp)
  have hcrit : fderiv ℝ Ψ (Y 0) = 0 := hC.critical _ (hY0.symm ▸ hx)
  have hdf : fderiv ℝ f =ᶠ[𝓝 (0 : ℝ × ℝ)]
      fun z => ε • ((fderiv ℝ Ψ (Y z)).comp (fderiv ℝ Y z)) := by
    filter_upwards [isOpen_orbitDisk.mem_nhds h0] with z hz
    have hzd := (hY.contDiffAt (isOpen_orbitDisk.mem_nhds hz)).differentiableAt (by simp)
    have hp := primitive_differentiableAt hF hC (in_section hX hz)
    exact ((((hp.hasFDerivAt.comp z hzd.hasFDerivAt).sub_const Ψ₀).const_mul ε).fderiv)
  refine ⟨hfd, ?_, by rw [hdf.eq_of_nhds]; simp [hcrit], ?_⟩
  · change ε * (Ψ (Y 0) - Ψ₀) = 0
    rw [hY0, hC.value _ hx, sub_self, mul_zero]
  intro v hv
  have hxU : Y 0 ∈ U := in_section hX h0
  have hpd : DifferentiableAt ℝ (fderiv ℝ Ψ) (Y 0) := primitive_fderiv_differentiableAt hF hC hxU
  have hdd := (h1.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hpcomp := hpd.hasFDerivAt.comp 0 h2.hasFDerivAt
  have hchain := (hpcomp.clm_comp hdd.hasFDerivAt).const_smul ε
  have hval : fderiv ℝ (fderiv ℝ f) 0 v v =
      ε * inner ℝ (fderiv ℝ Y 0 v) (primitiveHessian Ψ (Y 0) (fderiv ℝ Y 0 v)) := by
    rw [hdf.fderiv_eq, inner_hessian (primitive_gradient_differentiableAt hF hC hxU) hpd]
    have hh := hchain.fderiv
    simp only [Function.comp_def, Pi.smul_def] at hh
    rw [hh]
    simp [hcrit]
  rw [hval, hY0]
  apply transverse_pos hs hx (hC.extended.action.nonzero x (core_subset hF hx))
  intro t he
  have hdY : HasFDerivAt Y
      ((fderiv ℝ X (0,0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) 0 :=
    (product_differentiableAt hX (u := (0,0)) h0).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right 0 0)
  have hk : fderiv ℝ X (0,0) (1,0,0) = K x :=
    (product_fderiv_time hX hC.extended.action h0 0).trans (congrArg K hY0)
  rw [hdY.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ← hk, ← map_smul] at he
  have hev := (hX.bijective_deriv (0,0) h0).1 he
  exact hv (by simpa using! congrArg Prod.snd hev)

end

end QS.DefiniteDisk.Chart
