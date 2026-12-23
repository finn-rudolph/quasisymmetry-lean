module

public import QS.Proofs.CoreBinormalValley
public import QS.Proofs.CoreBinormalCompare
import QS.Proofs.CoreBinormalUniform
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The estimate supplied by the short paths in the rank-one case.
We use two maxima on compact sets. First reduce to the zero level of the
signed normal derivative, then to a critical point on that level. This avoids
any condition on the rate at which h grows in the degenerate direction. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

@[expose] def HasSmallOscillation (U Γ : Set E3) (s : E3 → ℝ) (I : Set ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ t₀ ∈ I, ∀ t ∈ I, t ≤ t₀ → ∀ g : E3 → ℝ,
    (∀ y ∈ inside U Γ s t, DifferentiableAt ℝ g y) → (∀ x ∈ Γ, g x = 0) →
    ∀ M : ℝ, 0 < M → (∀ y ∈ inside U Γ s t, ∀ i, |pd i g y| ≤ M) →
    ∀ y ∈ inside U Γ s t, |g y| ≤ η * M

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {o e : E3} {r c : ℝ}

theorem shrink_inside (hF : IsAngularFilling U Γ B p s I) {P : E3 → Prop}
    (hp : ∀ᶠ y in 𝓝ˢ Γ, P y) :
    ∃ t₀ ∈ I, ∀ t ∈ I, t ≤ t₀ → ∀ y ∈ inside U Γ s t, P y := by
  obtain ⟨V, ho, hΓ, hv⟩ := eventually_nhdsSet_iff_exists.mp hp
  obtain ⟨t₀, ht₀, he⟩ := hF.shrinking V ho hΓ
  refine ⟨t₀, ht₀, fun t _ ht y hy => hv y (he ?_)⟩
  rcases hy with hy | ⟨hy, hle⟩
  · exact Or.inl hy
  · exact Or.inr ⟨hy, hle.trans ht⟩

theorem small_oscillation (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hrank : ∀ x ∈ Γ, primitiveRank Ψ x = 1) (hΓ : IsAxisCircle Γ o e r)
    (hc : 0 < c) (fr : ∀ x ∈ Γ, IsKernelFrame B K p Ψ o e r c x) :
    HasSmallOscillation U Γ s I := by
  intro η hη
  obtain ⟨σ, hσ, hs, hl⟩ := signed_inside hF hC hrank
  let h := signed Ψ Ψ₀ σ
  let b := centerTest o Ψ σ
  let Z := alongCenter o e b
  have hU := hF.equilibrium.isOpen
  have hΓU := hF.axis.1
  have hΨ := hC.extended.primitive.smooth
  have hh : ContDiffOn ℝ ∞ h U := signed_smooth hΨ
  have hb : ContDiffOn ℝ ∞ b U := center_smooth hU hΨ o σ
  have hr : ContDiffOn ℝ ∞ (radial o) U := (radial_smooth o).contDiffOn
  have hz : ContDiffOn ℝ ∞ Z U := along_smooth hU hb o e
  have hpos (x) (hx : x ∈ Γ) : 0 < fderiv ℝ b x (radial o x) :=
    center_speed hΓ hx hC hU (hΓU hx) (fr x hx) hs hσ
  obtain ⟨C, h1⟩ := admits_barrier (compact_circle hΓ) hU hΓU hh hb hr.continuousOn
    (weight_continuous hr) (fun x hx => center_core hx hC o σ) hpos (half_pos hη)
  obtain ⟨D, h2⟩ := admits_barrier (compact_circle hΓ) hU hΓU hh
    (height_smooth o e).contDiffOn hz.continuousOn (weight_continuous hz)
    (fun x hx => height_core hΓ hx) (fun x hx => along_speed hΓ hx (hpos x hx)) (half_pos hη)
  have hreg : ∀ᶠ y in 𝓝ˢ Γ, 0 < fderiv ℝ b y (radial o y) ∧
      inner ℝ (cross (radial o y) e) (B y) ≠ 0 := by
    refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    have hm := hU.mem_nhds (hΓU hx)
    have hdb := ((hb.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply hr).continuousOn
    have hd := ((contDiffOn_cross hr (contDiffOn_const (c := e))).inner ℝ
      hF.equilibrium.field_smooth).continuousOn
    exact ((hdb.continuousAt hm).eventually (lt_mem_nhds (hpos x hx))).and
      ((hd.continuousAt hm).eventually_ne (frame_det hΓ hx (fr x hx) hc))
  obtain ⟨t₀, ht₀, hev⟩ := shrink_inside hF (hl.and (h1.and (h2.and hreg)))
  refine ⟨t₀, ht₀, ?_⟩
  intro t ht htle g hg hgΓ M hM hgM x hx
  have hE := (hF.enclosed t ht).1
  have hEU : inside U Γ s t ⊆ U := by
    rintro y (hy | ⟨hy, -⟩)
    · exact hΓU hy
    · exact hy.1
  have hdata := hev t ht htle
  have hdef (y) (hy : y ∈ inside U Γ s t) := (hdata y hy).1
  obtain ⟨y, hy, hy0, hxy⟩ := compare_zero hE (canDescend_inside hdef (radial o)) hM
    (fun y hy => (hdata y hy).2.1) hg (fun y hy => weight_bound _ (hgM y hy)) hx
  have hyb : b y = 0 :=
    (center_eq (differentiableAt_of_contDiffOn hU hΨ (hEU hy)) Ψ₀).trans hy0
  have hS : IsCompact (inside U Γ s t ∩ {y | b y = 0}) :=
    hE.of_isClosed_subset ((hb.continuousOn.mono hEU).preimage_isClosed_of_isClosed hE.isClosed
      (isClosed_singleton (x := (0:ℝ)))) inter_subset_left
  have hsl := canDescend_slice (b := b) (Z := Z) hdef
    (fun y hy => (hz.contDiffAt (hU.mem_nhds (hEU hy))).of_le (by simp))
    (fun y hy => eventually_of_mem (hU.mem_nhds (hEU hy)) fun z hz' =>
      ⟨differentiableAt_of_contDiffOn hU hb hz', along_killed _ _ _ _⟩)
  obtain ⟨z, hz', hz0, hyz⟩ := compare_zero hS hsl hM
    (fun z hz => (hdata z hz.1).2.2.1) (fun z hz => hg z hz.1)
    (fun z hz => weight_bound _ (hgM z hz.1)) (x := y) ⟨hy, hyb⟩
  obtain ⟨hspeed, hdet⟩ := (hdata z hz'.1).2.2.2
  have hzΓ := (hdef z hz'.1).1 (along_critical hC (hEU hz'.1)
    (differentiableAt_of_contDiffOn hU hΨ (hEU hz'.1)) hdet hspeed hz'.2 hz0)
  rw [hgΓ z hzΓ, abs_zero] at hyz
  linarith

end QS.CoreBinormal
