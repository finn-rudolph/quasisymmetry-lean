module

public import QS.Defs.CoreAction
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.AxialStrengthCore
import QS.Proofs.CoreActionDense
import QS.Proofs.CoreActionAxis
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.Real.Lemmas

/-! The normalized generator near the core.

* `eq_on_core_of_factor'`: a continuous function of the label off the core is constant on it.
* `fderiv_primitive_eq`: `dΨ = a(s) ds` off the core.
* `ratio_fderiv`, `ratio_gradient`, `ratio_critical`: the smooth ratio primitive `ρ = R(s)` has
  `dρ = (a/A)(s) ds` off the core and `dρ = 0` on it (two rays).
* `normalized_generator`: `V = (B + ∇ρ × B)/F` is smooth near the core, `K = A(s) V` off it, and
  `V = B/F` on it. -/

public section

namespace QS.CoreAction

open Set Filter Topology
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- A function continuous on a neighbourhood of the core that factors through the label off the
core is constant on the core. -/
theorem eq_on_core_of_factor' (hF : IsAngularFilling U Γ B p s I) {N : Set E3} (hN : IsOpen N)
    (hΓN : Γ ⊆ N) {f : E3 → ℝ} {g : ℝ → ℝ} (hf : ContinuousOn f N)
    (hfg : ∀ y ∈ N \ Γ, f y = g (s y)) : ∀ x ∈ Γ, ∀ y ∈ Γ, f x = f y := by
  intro x hx y hy
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δx, hδx, hx'⟩ := Metric.continuousAt_iff.1
    (hf.continuousAt (hN.mem_nhds (hΓN hx))) (ε / 2) hε2
  obtain ⟨δy, hδy, hy'⟩ := Metric.continuousAt_iff.1
    (hf.continuousAt (hN.mem_nhds (hΓN hy))) (ε / 2) hε2
  obtain ⟨ηx, hηx, hbx⟩ := Metric.isOpen_iff.1 hN x (hΓN hx)
  obtain ⟨ηy, hηy, hby⟩ := Metric.isOpen_iff.1 hN y (hΓN hy)
  obtain ⟨t₁, ht₁, h₁⟩ := Axial.exists_leaf_near hF hx (lt_min hδx hηx)
  obtain ⟨t₂, ht₂, h₂⟩ := Axial.exists_leaf_near hF hy (lt_min hδy hηy)
  have hmin : min t₁ t₂ ∈ I := by
    rcases min_choice t₁ t₂ with h | h <;> rw [h]
    · exact ht₁
    · exact ht₂
  obtain ⟨z, hz, hzx⟩ := h₁ _ hmin (min_le_left _ _)
  obtain ⟨w, hw, hwy⟩ := h₂ _ hmin (min_le_right _ _)
  have hzN : z ∈ N := hbx (lt_of_lt_of_le hzx (min_le_right _ _))
  have hwN : w ∈ N := hby (lt_of_lt_of_le hwy (min_le_right _ _))
  have hzw : f z = f w := by
    rw [hfg z ⟨hzN, hz.1.2⟩, hfg w ⟨hwN, hw.1.2⟩, hz.2, hw.2]
  calc dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
    _ = dist (f z) (f x) + dist (f w) (f y) := by rw [dist_comm, hzw]
    _ ≤ ε / 2 + ε / 2 :=
        add_le_add (hx' (lt_of_lt_of_le hzx (min_le_left _ _))).le
          (hy' (lt_of_lt_of_le hwy (min_le_left _ _))).le
    _ = ε := add_halves ε

/-- `dΨ = a(s) ds` off the core. -/
theorem fderiv_primitive_eq (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) :
    ∀ y ∈ U \ Γ, fderiv ℝ Ψ y = a (s y) • fderiv ℝ s y := by
  intro y hy
  ext1 w
  rw [fderiv_eq_inner_gradient, hR.speed y hy, real_inner_smul_left, ← fderiv_eq_inner_gradient]
  rfl

/-! ### The ratio primitive and the normalized generator -/

section Ratio

variable (hF : IsAngularFilling U Γ B p s I) (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a)
  {N : Set E3} {ρ : E3 → ℝ} {R : ℝ → ℝ} (hN : IsOpen N) (hΓN : Γ ⊆ N) (hNU : N ⊆ U)
  (hρ : ContDiffOn ℝ ∞ ρ N)
  (hρR : ∀ y ∈ N \ Γ, A (s y) ≠ 0 ∧ ρ y = R (s y) ∧ HasDerivAt R (a (s y) / A (s y)) (s y))
include hF hN hΓN hNU hρ hρR

omit hΓN hρ in
theorem ratio_fderiv : ∀ y ∈ N \ Γ, fderiv ℝ ρ y = (a (s y) / A (s y)) • fderiv ℝ s y := by
  intro y hy
  have hV : IsOpen (N \ Γ) := hN.sdiff (by
    obtain ⟨-, γ, L, hγ, hrange, -⟩ := hF.axis
    rw [← hrange]
    exact (hγ.periodic.compact_of_continuous hγ.period_pos.ne'
      hγ.contDiff.continuous).isClosed)
  have hev : ρ =ᶠ[𝓝 y] R ∘ s :=
    Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz => (hρR z hz).2.1
  have hs : DifferentiableAt ℝ s y :=
    (hF.label.smooth.contDiffAt ((isOpen_diff_core hF).mem_nhds ⟨hNU hy.1, hy.2⟩)).differentiableAt
      (by simp)
  rw [hev.fderiv_eq]
  exact ((hρR y hy).2.2.comp_hasFDerivAt y hs.hasFDerivAt).fderiv

omit hΓN hρ in
theorem ratio_gradient : ∀ y ∈ N \ Γ, gradient ρ y = (a (s y) / A (s y)) • gradient s y := by
  intro y hy
  simp only [gradient, ratio_fderiv hF hN hNU hρR y hy, map_smul]

omit hNU in
/-- The ratio primitive is critical on the core (two rays). -/
theorem ratio_critical : ∀ x ∈ Γ, fderiv ℝ ρ x = 0 := by
  have hconst := eq_on_core_of_factor' hF hN hΓN hρ.continuousOn fun y hy => (hρR y hy).2.1
  obtain ⟨t₁, ht₁, hsub⟩ := hF.shrinking N hN hΓN
  intro x hx
  refine Axial.fderiv_eq_zero_of_leafwise hF ht₁ (c := ρ x) (fun y hy => hconst y hy x hx)
    (fun t _ htt y hy z hz => ?_) hx
    ((hρ.contDiffAt (hN.mem_nhds (hΓN hx))).differentiableAt (by simp))
  have hyN : y ∈ N := hsub (Axial.inside_mono htt (Axial.leaf_subset_inside hy))
  have hzN : z ∈ N := hsub (Axial.inside_mono htt (Axial.leaf_subset_inside hz))
  rw [(hρR y ⟨hyN, hy.1.2⟩).2.1, (hρR z ⟨hzN, hz.1.2⟩).2.1, hy.2, hz.2]

include hR in
/-- The normalized generator `V = (B + ∇ρ × B)/F`: smooth near the core, `K = A(s) V` off it,
and `V = B/F` on it. -/
theorem normalized_generator :
    ContDiffOn ℝ ∞ (fun y => (strengthSq B y)⁻¹ • (B y + cross (gradient ρ y) (B y))) N ∧
    (∀ y ∈ N \ Γ, K y = A (s y) • ((strengthSq B y)⁻¹ • (B y + cross (gradient ρ y) (B y)))) ∧
    ∀ y ∈ Γ, (strengthSq B y)⁻¹ • (B y + cross (gradient ρ y) (B y)) =
      (strengthSq B y)⁻¹ • B y := by
  have hB := (field_contDiffOn hF).mono hNU
  refine ⟨?_, fun y hy => ?_, fun y hy => ?_⟩
  · refine (((Axial.contDiffOn_strengthSq hF).mono hNU).inv fun y hy => ?_).smul
      (hB.add (contDiffOn_cross (contDiffOn_gradient hρ hN) hB))
    unfold strengthSq
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.equilibrium.nonzero y (hNU hy)))
  · have hyU : y ∈ U \ Γ := ⟨hNU hy.1, hy.2⟩
    have hA0 := (hρR y hy).1
    have hF0 : strengthSq B y ≠ 0 := by
      unfold strengthSq
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.equilibrium.nonzero y hyU.1))
    have hdec := hR.decomposition y hyU
    rw [ratio_gradient hF hN hNU hρR y hy, cross_smul_left, smul_smul, mul_comm,
      ← smul_smul, smul_add, smul_smul (A (s y)) (a (s y) / A (s y)),
      mul_div_cancel₀ _ hA0, ← hdec, smul_smul, inv_mul_cancel₀ hF0, one_smul]
  · have h0 : gradient ρ y = 0 :=
      gradient_eq_zero_of_fderiv_eq_zero (ratio_critical hF hN hΓN hρ hρR y hy)
    rw [h0, cross_zero_left, add_zero]

end Ratio

end QS.CoreAction
