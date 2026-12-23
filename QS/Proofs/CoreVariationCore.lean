module

public import QS.Proofs.CoreVariation
public import QS.Defs.CoreAction
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousOn

/-! The variation setting near a circular core from the data of `CoreActionExtension`.

For every angular filling and every `HasCoreData` on it, `setting_of_coreData` gives the
hypotheses `Setting W B K p` of `QS/Proofs/CoreVariation.lean` on the open set
`W = {x ∈ U | 0 < B·K}`, which contains the core (`core_subset_positive`).
No circle, rotation, rank or Hessian condition enters, so `BinormalTraceRotation`,
`BinormalKernelRotation` and `ZeroHessianRotation` can all use it.

* `KF = 0`: `HasCoreData.strength_invariant`.
* `Kp = 0`: pressure is constant on each regular level (`IsRegularLabel.pressure`), the action
  keeps the label (`IsRegularAngularAction.label_invariant`), and `p` is constant on `Γ`.
* `KA = 0`: `A = A(s)` off `Γ` and `A = A₀` on `Γ`.
* `DA = 0`: `A = A(s)` with `Bs = 0` off `Γ`; on `Γ`, `B ∥ K`. -/

public section

namespace QS.CoreVariation

open scoped ContDiff Topology
open Filter Set

/-- A function invariant along the orbit of `x` is killed by the generator. -/
theorem fderiv_generator_eq_zero_of_invariant {Φ : ℝ → E3 → E3} {K : E3 → E3} {f : E3 → ℝ}
    {x : E3} (hf : DifferentiableAt ℝ f x) (h0 : Φ 0 x = x)
    (hvel : HasDerivAt (fun w => Φ w x) (K (Φ 0 x)) 0)
    (hinv : ∀ v : ℝ, f (Φ v x) = f x) : fderiv ℝ f x (K x) = 0 := by
  rw [h0] at hvel
  have hf' : HasFDerivAt f (fderiv ℝ f x) ((fun w => Φ w x) 0) := by
    simp only [h0]; exact hf.hasFDerivAt
  have h1 := hf'.comp_hasDerivAt (0 : ℝ) hvel
  have h2 : HasDerivAt (f ∘ fun w => Φ w x) 0 0 := by
    have : (f ∘ fun w => Φ w x) = fun _ => f x := funext fun w => hinv w
    rw [this]; exact hasDerivAt_const 0 (f x)
  exact h1.unique h2

section Core

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}

private theorem orbit_mem_regular (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3}
    (hx : x ∈ U \ Γ) (v : ℝ) : Φ v x ∈ U \ Γ := by
  rw [← hC.extended.regular.action.image_eq v]; exact ⟨x, hx, rfl⟩

private theorem orbit_mem_core (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3}
    (hx : x ∈ Γ) (v : ℝ) : Φ v x ∈ Γ := by
  rw [← hC.orbit x hx]; exact ⟨v, rfl⟩

private theorem pressure_invariant (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) (v : ℝ) :
    p (Φ v x) = p x := by
  by_cases hΓ : x ∈ Γ
  · obtain ⟨p₀, hp₀⟩ := hC.axial.pressure_eq
    rw [hp₀ _ (orbit_mem_core hC hΓ v), hp₀ x hΓ]
  · have hxr : x ∈ U \ Γ := ⟨hx, hΓ⟩
    have ht : s x ∈ I := by rw [← hF.label.image_eq]; exact ⟨x, hxr, rfl⟩
    exact hF.label.pressure (s x) ht (Φ v x)
      ⟨orbit_mem_regular hC hxr v, hC.extended.regular.label_invariant x hxr v⟩ x ⟨hxr, rfl⟩

private theorem pairing_invariant (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3}
    (hx : x ∈ U) (v : ℝ) : angularPairing B K (Φ v x) = angularPairing B K x := by
  by_cases hΓ : x ∈ Γ
  · rw [hC.pairing _ (orbit_mem_core hC hΓ v), hC.pairing x hΓ]
  · have hxr : x ∈ U \ Γ := ⟨hx, hΓ⟩
    rw [hC.extended.regular.pairing _ (orbit_mem_regular hC hxr v),
      hC.extended.regular.label_invariant x hxr v, hC.extended.regular.pairing x hxr]

private theorem killed (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {f : E3 → ℝ} {x : E3}
    (hx : x ∈ U) (hf : DifferentiableAt ℝ f x) (hinv : ∀ v : ℝ, f (Φ v x) = f x) :
    fderiv ℝ f x (K x) = 0 :=
  fderiv_generator_eq_zero_of_invariant hf (hC.extended.action.zero x hx)
    (hC.extended.action.velocity x hx 0) hinv

private theorem field_at (hF : IsAngularFilling U Γ B p s I) {x : E3} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ B x :=
  hF.equilibrium.field_smooth.contDiffAt (hF.equilibrium.isOpen.mem_nhds hx)

private theorem generator_at (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ K x :=
  hC.extended.action.generator_smooth.contDiffAt (hF.equilibrium.isOpen.mem_nhds hx)

private theorem dpairing (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ (angularPairing B K) x := by
  have e : angularPairing B K = fun y => inner ℝ (B y) (K y) := rfl
  rw [e]
  exact ((field_at hF hx).differentiableAt (by simp)).inner ℝ
    ((generator_at hF hC hx).differentiableAt (by simp))

private theorem pairing_killed' (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) :
    fderiv ℝ (angularPairing B K) x (K x) = 0 :=
  killed hC hx (dpairing hF hC hx) (pairing_invariant hC hx)

private theorem pairing_transport' (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ U) :
    fderiv ℝ (angularPairing B K) x (B x) = 0 := by
  by_cases hΓ : x ∈ Γ
  · have hA₀ : A₀ ≠ 0 := hC.pairing_pos.ne'
    have hF₀ : F₀ ≠ 0 := hC.axial.positive.ne'
    have hB : B x = (F₀ / A₀) • K x := by
      rw [hC.generator x hΓ, smul_smul]
      field_simp
      simp
    rw [hB, map_smul, pairing_killed' hF hC hx, smul_zero]
  · have hxr : x ∈ U \ Γ := ⟨hx, hΓ⟩
    have hev : angularPairing B K =ᶠ[𝓝 x] A ∘ s :=
      Filter.eventually_of_mem (hF.label.isOpen.mem_nhds hxr) fun y hy =>
        hC.extended.regular.pairing y hy
    have ht : s x ∈ I := by rw [← hF.label.image_eq]; exact ⟨x, hxr, rfl⟩
    have hA : DifferentiableAt ℝ A (s x) :=
      (hC.extended.regular.pairing_smooth.contDiffAt
        (hF.label.interval_open.mem_nhds ht)).differentiableAt (by simp)
    have hs : DifferentiableAt ℝ s x :=
      (hF.label.smooth.contDiffAt (hF.label.isOpen.mem_nhds hxr)).differentiableAt (by simp)
    have hBs : fderiv ℝ s x (B x) = 0 := by
      rw [fderiv_eq_inner_gradient, real_inner_comm]; exact hF.label.tangent x hxr
    rw [hev.fderiv_eq, fderiv_comp x hA hs, ContinuousLinearMap.comp_apply, hBs, map_zero]

/-- The open set of positive pairing in the solid. -/
theorem isOpen_positive (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    IsOpen (U ∩ angularPairing B K ⁻¹' Set.Ioi 0) := by
  have hc : ContinuousOn (angularPairing B K) U := fun x hx =>
    (dpairing hF hC hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage hF.equilibrium.isOpen isOpen_Ioi

/-- The core lies in the region of positive pairing. -/
theorem core_subset_positive (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    Γ ⊆ U ∩ angularPairing B K ⁻¹' Set.Ioi 0 := fun x hx =>
  ⟨hF.axis.1 hx, by
    show 0 < angularPairing B K x
    rw [hC.pairing x hx]; exact hC.pairing_pos⟩

/-- The local hypotheses for the variation identities hold where `B·K > 0`. -/
theorem setting_of_coreData (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    Setting (U ∩ angularPairing B K ⁻¹' Set.Ioi 0) B K p where
  isOpen := isOpen_positive hF hC
  field_smooth := hF.equilibrium.field_smooth.mono inter_subset_left
  pressure_smooth := hF.equilibrium.pressure_smooth.mono inter_subset_left
  generator_smooth := hC.extended.action.generator_smooth.mono inter_subset_left
  solenoidal x hx := hF.equilibrium.solenoidal x hx.1
  balance x hx := hF.equilibrium.balance x hx.1
  commute x hx := hC.commute x hx.1
  generator_solenoidal x hx := hC.solenoidal x hx.1
  strength_killed x hx := by
    have hB := (field_at hF hx.1).norm_sq ℝ
    exact killed hC hx.1 (hB.differentiableAt (by simp)) (hC.strength_invariant x hx.1)
  pressure_killed x hx :=
    killed hC hx.1 ((hF.equilibrium.pressure_smooth.contDiffAt
      (hF.equilibrium.isOpen.mem_nhds hx.1)).differentiableAt (by simp))
      (pressure_invariant hF hC hx.1)
  pairing_killed x hx := pairing_killed' hF hC hx.1
  pairing_transport x hx := pairing_transport' hF hC hx.1
  pairing_ne x hx := (show 0 < angularPairing B K x from hx.2).ne'

/-- An open neighborhood of the core in `U` with positive pairing and the variation setting. -/
theorem exists_setting_near_core (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    ∃ W : Set E3, IsOpen W ∧ Γ ⊆ W ∧ W ⊆ U ∧ (∀ x ∈ W, 0 < angularPairing B K x) ∧
      Setting W B K p :=
  ⟨_, isOpen_positive hF hC, core_subset_positive hF hC, inter_subset_left,
    fun _ hx => hx.2, setting_of_coreData hF hC⟩

end Core

end QS.CoreVariation
