module

public import QS.Defs.CoreAction
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.CoreActionCongr
import QS.Proofs.CoreActionDense
import QS.Proofs.CoreActionAxis
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The local products at the core from a slice of the extended action.

* `primitive_eq_pairing_smul`: `dΨ = A dρ` on the whole tube `N`, from `dρ = (a/A)(s) ds` off the
  core and continuity.
* `hasCoreProducts_of`: given orbit products of the extended action inside any neighbourhood of
  the core (the slice theorem), `HasCoreProducts`. The trajectory clause, `Γ ⊆ W` and the return
  time follow from the product, freeness and invariance of `A`. -/

public section

namespace QS.CoreAction

open Set Filter Topology
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- `dΨ = A dρ` on the tube, where `A = B·K`. -/
theorem primitive_eq_pairing_smul (hF : IsAngularFilling U Γ B p s I)
    (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) (hA : IsFreeCircleAction U Φ K)
    (hP : IsActionPrimitive U B K Ψ) {N : Set E3} {ρ : E3 → ℝ} (hN : IsOpen N) (hNU : N ⊆ U)
    (hρ : ContDiffOn ℝ ∞ ρ N)
    (hρd : ∀ y ∈ N \ Γ, A (s y) ≠ 0 ∧ fderiv ℝ ρ y = (a (s y) / A (s y)) • fderiv ℝ s y) :
    ∀ y ∈ N, fderiv ℝ Ψ y = angularPairing B K y • fderiv ℝ ρ y := by
  have hU := isOpen_solid hF
  refine eqOn_of_eqOn_diff' hF hN
    ((hP.smooth.continuousOn_fderiv_of_isOpen hU (by simp)).mono hNU)
    (((pairing_continuousOn hF hA).mono hNU).smul
      (hρ.continuousOn_fderiv_of_isOpen hN (by simp))) fun y hy => ?_
  obtain ⟨hA0, hdρ⟩ := hρd y hy
  have hyU : y ∈ U \ Γ := ⟨hNU hy.1, hy.2⟩
  ext1 w
  simp only [smul_apply, smul_eq_mul]
  rw [hdρ, hR.pairing y hyU, fderiv_eq_inner_gradient Ψ, hR.speed y hyU, real_inner_smul_left,
    ← fderiv_eq_inner_gradient]
  simp only [smul_apply, smul_eq_mul]
  field_simp

theorem sameAngle_two_pi : SameAngle (2 * Real.pi) 0 := ⟨1, by simp⟩

theorem le_of_sameAngle {τ : ℝ} (hτ : 0 < τ) (h : SameAngle τ 0) : 2 * Real.pi ≤ τ := by
  obtain ⟨k, hk⟩ := h
  rw [sub_zero] at hk
  have hπ : 0 < 2 * Real.pi := by positivity
  have hk0 : (0 : ℝ) < k := by
    by_contra hle
    have hle' : (k : ℝ) ≤ 0 := not_lt.1 hle
    nlinarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Int.cast_pos.1 hk0 : (0 : ℤ) < k)
  rw [hk]
  nlinarith

/-- The products at the core, from the slice theorem for the extended action. -/
theorem hasCoreProducts_of (hF : IsAngularFilling U Γ B p s I)
    (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) (hA : IsFreeCircleAction U Φ K)
    (hP : IsActionPrimitive U B K Ψ)
    (hslice : ∀ x ∈ U, ∀ N : Set E3, IsOpen N → (∀ v : ℝ, Φ v x ∈ N) →
      ∃ X : ℝ × ℝ × ℝ → E3, IsOrbitProduct U Φ x X ∧ X '' solidCover ⊆ N)
    (horbit : ∀ x ∈ Γ, Set.range (fun v => Φ v x) = Γ)
    (hpos : ∀ x ∈ Γ, 0 < angularPairing B K x) (hcrit : ∀ x ∈ Γ, fderiv ℝ Ψ x = 0)
    {N : Set E3} {ρ : E3 → ℝ} (hN : IsOpen N) (hΓN : Γ ⊆ N) (hNU : N ⊆ U)
    (hρ : ContDiffOn ℝ ∞ ρ N)
    (hρd : ∀ y ∈ N \ Γ, A (s y) ≠ 0 ∧ fderiv ℝ ρ y = (a (s y) / A (s y)) • fderiv ℝ s y) :
    HasCoreProducts U Γ B Φ K Ψ := by
  have hU := isOpen_solid hF
  have hΓU : Γ ⊆ U := hF.axis.1
  have hAc := pairing_continuousOn hF hA
  have hdΨ := primitive_eq_pairing_smul hF hR hA hP hN hNU hρ hρd
  have hAinv := pairing_invariant_solid hF hR hA
  intro x hx
  set N' : Set E3 := N ∩ (U ∩ angularPairing B K ⁻¹' Ioi 0) with hN'
  have hN'o : IsOpen N' := hN.inter (hAc.isOpen_inter_preimage hU isOpen_Ioi)
  have horb : ∀ v : ℝ, Φ v x ∈ Γ := fun v => horbit x hx ▸ mem_range_self v
  obtain ⟨X, hX, hXN⟩ := hslice x (hΓU hx) N' hN'o fun v =>
    ⟨hΓN (horb v), hΓU (horb v), hpos _ (horb v)⟩
  set W := X '' solidCover with hW
  have hWN : W ⊆ N := fun y hy => (hXN hy).1
  have hWpos : ∀ y ∈ W, 0 < angularPairing B K y := fun y hy => (hXN hy).2.2
  have hWU : W ⊆ U := hX.subset
  have hWinv : ∀ y ∈ W, ∀ τ : ℝ, Φ τ y ∈ W := by
    rintro y ⟨u, hu, rfl⟩ τ
    refine ⟨(u.1 + τ, u.2), hu, ?_⟩
    exact hX.equivariant u.2 hu u.1 τ
  have hρΓ : ∀ y ∈ Γ, fderiv ℝ ρ y = 0 := by
    intro y hy
    have h1 := hdΨ y (hΓN hy)
    rw [hcrit y hy] at h1
    exact ((smul_eq_zero.1 h1.symm).resolve_left (hpos y hy).ne')
  have hρdiff : ∀ y ∈ N, DifferentiableAt ℝ ρ y := fun y hy =>
    (hρ.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
  have hρconst : ∀ y ∈ Γ, ρ y = ρ x := fun y hy =>
    Axial.eq_on_axis_of_fderiv_field_eq_zero hF.axis (fun z hz => hρdiff z (hΓN hz))
      (fun z hz => by rw [hρΓ z hz]; rfl) y hy x hx
  have hfd : ∀ y, fderiv ℝ (fun z => ρ z - ρ x) y = fderiv ℝ ρ y := fun y =>
    fderiv_sub_const (ρ x)
  refine ⟨X, fun z => ρ z - ρ x, hX, ?_⟩
  dsimp only
  refine ⟨?_, hWpos, (hρ.mono hWN).sub contDiffOn_const, fun y hy => ⟨?_, ?_⟩, fun y hy => ?_,
    ?_, fun y hy => ⟨fun t => ⟨?_, ?_⟩, ?_, fun t ht hty => ?_⟩⟩
  · -- the core lies in the product
    intro y hy
    rw [← horbit x hx] at hy
    obtain ⟨v, rfl⟩ := hy
    refine ⟨(v, 0, 0), by simp [solidCover], ?_⟩
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ orbitDisk := by simp [orbitDisk]
    have := hX.equivariant (0, 0) h0 0 v
    rw [zero_add] at this
    rw [this, hX.base]
  · rw [hρconst y hy, sub_self]
  · rw [hfd, hρΓ y hy]
  · rw [hfd]; exact hdΨ y (hWN hy)
  · -- the normalized generator is smooth
    exact ((pairing_contDiffOn hF hA).mono hWU).inv (fun y hy => (hWpos y hy).ne') |>.smul
      (hA.generator_smooth.mono hWU)
  · exact hWinv y hy _
  · -- the trajectory of `K/A`
    have hyU := hWU hy
    have h1 : HasDerivAt (fun t : ℝ => t / angularPairing B K y)
        (1 / angularPairing B K y) t := by
      simpa using (hasDerivAt_id t).div_const (angularPairing B K y)
    have h2 := (hA.velocity y hyU (t / angularPairing B K y)).scomp t h1
    rw [hAinv y hyU, one_div] at *
    exact h2
  · -- one turn returns
    have hyU := hWU hy
    rw [mul_div_assoc, div_self (hWpos y hy).ne', mul_one]
    exact (hA.free y hyU _).2 sameAngle_two_pi
  · -- and no earlier return
    have hyU := hWU hy
    have hAy := hWpos y hy
    have hτ : 0 < t / angularPairing B K y := div_pos ht hAy
    have h := le_of_sameAngle hτ ((hA.free y hyU _).1 hty)
    rwa [le_div_iff₀ hAy] at h

end QS.CoreAction
