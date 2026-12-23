module

public import QS.Proofs.DefiniteChartSection
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.CoreActionSlice
import QS.Proofs.DefiniteDiskScale
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Banach

/-! The Morse orbit product can be taken inside the region of validity of
the signed label. The scale c of the quadratic primitive is allowed either sign. -/

public section

namespace QS.DefiniteDisk.Chart

open Set Filter BoozerDisk PrimitiveRank
open scoped ContDiff Topology

variable {U Γ N : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε : ℝ} {x : E3}
  {X : ℝ × ℝ × ℝ → E3}

theorem reindex (hX : IsOrbitProduct U Φ x X) {G : ℝ × ℝ → ℝ × ℝ}
    (h0 : G 0 = 0) (hs : ContDiffOn ℝ ∞ G orbitDisk) (hm : MapsTo G orbitDisk orbitDisk)
    (hi : InjOn G orbitDisk) (hb : ∀ z ∈ orbitDisk, Function.Bijective (fderiv ℝ G z)) :
    IsOrbitProduct U Φ x (fun y => X (y.1, G y.2)) := by
  let S := fun y : ℝ × ℝ × ℝ => (y.1, G y.2)
  have hSs : ContDiffOn ℝ ∞ S solidCover :=
    contDiffOn_fst.prodMk (hs.comp contDiffOn_snd (fun _ hz => hz))
  have hSm : MapsTo S solidCover solidCover := fun _ hz => hm hz
  have hs' : ContDiffOn ℝ ∞ (X ∘ S) solidCover := hX.smooth.comp hSs hSm
  have hd : ∀ y ∈ solidCover, Function.Bijective (fderiv ℝ (X ∘ S) y) := by
    intro y hy
    have hG : DifferentiableAt ℝ G y.2 :=
      (hs.contDiffAt (isOpen_orbitDisk.mem_nhds hy)).differentiableAt (by simp)
    have hSd : HasFDerivAt S ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ G y.2)) y :=
      HasFDerivAt.prodMap y (hasFDerivAt_id y.1) hG.hasFDerivAt
    rw [fderiv_comp _ (product_differentiableAt hX (hSm hy)) hSd.differentiableAt, hSd.fderiv]
    apply (hX.bijective_deriv _ (hSm hy)).comp
    constructor
    · intro u v huv
      have h₁ := congrArg Prod.fst huv
      have h₂ := congrArg Prod.snd huv
      exact Prod.ext h₁ ((hb _ hy).1 h₂)
    · intro u
      obtain ⟨w,hw⟩ := (hb _ hy).2 u.2
      exact ⟨(u.1,w), Prod.ext rfl hw⟩
  refine ⟨hs', ?_, ?_, ?_, hd, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    have hstrict := (hs'.contDiffAt (isOpen_solidCover.mem_nhds hy)).hasStrictFDerivAt_fderiv
      (by simp)
    change (X ∘ S) '' solidCover ∈ 𝓝 ((X ∘ S) y)
    rw [← hstrict.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr (hd y hy).2)]
    exact image_mem_map (isOpen_solidCover.mem_nhds hy)
  · rintro _ ⟨y,hy,rfl⟩
    exact product_mem hX (hSm hy)
  · change X (0, G 0) = x
    rw [h0]
    exact hX.base
  · intro y hy w hw
    change X (S y) = X (S w) ↔ _
    rw [hX.fibers _ (hSm hy) _ (hSm hw)]
    exact and_congr (hi.eq_iff hy hw) Iff.rfl
  · exact fun _ hz v t => hX.equivariant _ (hm hz) v t

theorem rescaled_morse {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (disc (1/2)))
    (hz : f 0 = 0) (hd : fderiv ℝ f 0 = 0)
    (hp : ∀ v : ℝ × ℝ, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 v v) :
    ∃ (d : ℝ) (G : ℝ × ℝ → ℝ × ℝ), 0 < d ∧ G 0 = 0 ∧ ContDiffOn ℝ ∞ G orbitDisk ∧
      MapsTo G orbitDisk orbitDisk ∧ InjOn G orbitDisk ∧
      (∀ z ∈ orbitDisk, Function.Bijective (fderiv ℝ G z)) ∧
      ∀ z ∈ orbitDisk, f (G z) = d * ψ z := by
  obtain ⟨δ, G, hδ, h0, hs, hm, hi, hb, he⟩ := morse (by norm_num) hf hz hd hp
  rw [disc_half] at hm
  let b := Real.sqrt (2 * δ)
  have hbp : 0 < b := by unfold b; positivity
  have hb2 : b ^ 2 = 2 * δ := Real.sq_sqrt (by positivity)
  let S := b • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hSm : MapsTo S orbitDisk (disc δ) := by
    intro z hz
    rw [← disc_half] at hz
    change ψ (b • z) < δ
    rw [psi_smul, hb2]
    change ψ z < 1/2 at hz
    nlinarith
  have hSb : Function.Bijective S := by
    refine ⟨smul_right_injective _ hbp.ne', fun z => ⟨b⁻¹ • z, ?_⟩⟩
    change b • (b⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hbp.ne', one_smul]
  refine ⟨2 * b ^ 2, G ∘ S, by positivity, by simp [h0], hs.comp S.contDiff.contDiffOn hSm,
    hm.comp hSm, hi.comp hSb.1.injOn hSm, ?_, ?_⟩
  · intro z h
    rw [fderiv_comp _ ((hs.contDiffAt ((open_disc _).mem_nhds (hSm h))).differentiableAt
      (by simp)) S.differentiableAt, S.fderiv]
    exact (hb _ (hSm h)).comp hSb
  · intro z h
    rw [Function.comp_apply, he _ (hSm h)]
    have heq : ψ (S z) = b ^ 2 * ψ z := psi_smul b z
    unfold ψ at *
    linarith

end QS.DefiniteDisk.Chart
