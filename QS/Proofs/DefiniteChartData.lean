module

public import QS.Proofs.DefiniteChartProduct
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.CoreActionSlice
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The local orbit product, its quadratic primitive, and the two physical
profiles inherited from the signed label. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open Set Filter BoozerDisk PrimitiveRank
open scoped ContDiff Topology

structure MorseData (U Γ : Set E3) (B : E3 → E3) (p : E3 → ℝ) (Φ : ℝ → E3 → E3)
    (K : E3 → E3) (Ψ : E3 → ℝ) (Ψ₀ : ℝ) (x : E3) (X : ℝ × ℝ × ℝ → E3) (c : ℝ)
    (G P : ℝ → ℝ) : Prop where
  core : x ∈ Γ
  prod : IsOrbitProduct U Φ x X
  ne : c ≠ 0
  smooth_G : ContDiffOn ℝ ∞ G (Ico 0 (1/2))
  smooth_P : ContDiffOn ℝ ∞ P (Ico 0 (1/2))
  primitive : ∀ z ∈ orbitDisk, ∀ l : ℝ, Ψ (X (l,z)) = Ψ₀ + c * ψ z
  pairing : ∀ z ∈ orbitDisk, ∀ l : ℝ, angularPairing B K (X (l,z)) = G (ψ z)
  pressure : ∀ z ∈ orbitDisk, ∀ l : ℝ, p (X (l,z)) = P (ψ z)

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε : ℝ}

theorem exists_morse_data (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hs : HasPrimitiveSignature Γ K Ψ 2 ε) :
    ∃ x X c G P, MorseData U Γ B p Φ K Ψ Ψ₀ x X c G P := by
  obtain ⟨x,hx⟩ := core_nonempty hF
  obtain ⟨t, ht, -, AP, P, δ, -, -, -, -, hAP, hP, hl⟩ := signedLabel_of hF hC hs (by decide)
  have horb : ∀ v, Φ v x ∈ interior (inside U Γ s t) :=
    fun v => (hF.enclosed t ht).2 (orbit_mem_core hC hx v)
  obtain ⟨Y, hy, hyN⟩ := CoreAction.exists_orbitProduct' U Φ K hF.equilibrium.isOpen
    hC.extended.action x (core_subset hF hx) _ isOpen_interior horb
  obtain ⟨hf, hz, hd, hp⟩ := section_jets hF hC hs hx hy
  obtain ⟨d, u, hd0, hu0, hu, hm, hi, hb, he⟩ := rescaled_morse hf hz hd hp
  let X := fun y : ℝ × ℝ × ℝ => Y (y.1, u y.2)
  have hX : IsOrbitProduct U Φ x X := reindex hy hu0 hu hm hi hb
  have hval : ∀ z ∈ orbitDisk, ∀ l : ℝ, ε * (Ψ (X (l,z)) - Ψ₀) = d * ψ z := by
    intro z h l
    rw [product_shift hX h l, primitive_invariant hF hC (in_section hX h)]
    exact he z h
  have hscalar : ∀ z ∈ orbitDisk, ∀ l : ℝ, d * ψ z ∈ Ico 0 δ ∧
      angularPairing B K (X (l,z)) = AP (d * ψ z) ∧ p (X (l,z)) = P (d * ψ z) := by
    intro z h l
    rw [← hval z h l]
    exact hl _ (interior_subset (hyN ⟨(l,u z), hm h, rfl⟩))
  have hm' : MapsTo (fun v => d * v) (Ico 0 (1/2)) (Ico 0 δ) := by
    intro v hv
    have h := axis_mem hv
    rw [disc_half] at h
    simpa only [psi_sqrt hv.1] using (hscalar _ h 0).1
  have hc : ε ≠ 0 := by rcases hs.sign with h | h <;> rw [h] <;> norm_num
  refine ⟨x,X,d / ε,fun v => AP (d * v),fun v => P (d * v),hx,hX,div_ne_zero hd0.ne' hc,
    hAP.comp (by fun_prop) hm', hP.comp (by fun_prop) hm', ?_,
    fun z h l => (hscalar z h l).2.1, fun z h l => (hscalar z h l).2.2⟩
  intro z h l
  have hh := hval z h l
  field_simp
  linarith

end QS.DefiniteDisk.Chart
