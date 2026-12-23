module

public import QS.Defs.CoreAction
public import QS.Defs.Frenet
public import QS.Defs.RotationMatch
public import QS.Statements.ClosedFrenetCircle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Basic

/-! The core orbit and the pairing near the core for `CircleRotation`.

* The action orbit through a core point is a closed curve of constant speed with image `Γ`
  (`coreOrbit_isConstantSpeedOrbit`); with the second part of `ClosedFrenetCircle` it orients
  the circle (`core_orientation`).
* The pairing is positive on all levels below some cutoff (`exists_pairing_pos`). -/

namespace QS

/-- On the core the squared speed of the generator is `A₀² / F₀`. -/
theorem norm_sq_generator_on_core {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ Γ) :
    ‖K x‖ ^ 2 = A₀ / F₀ * A₀ := by
  have hp : inner ℝ (B x) (K x) = A₀ := core.pairing x hx
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 1 [core.generator x hx]
  rw [real_inner_smul_left, hp]

/-- The action orbit through a core point has constant speed and least period 2π. -/
public theorem coreOrbit_isConstantSpeedOrbit {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    {I : Set ℝ} {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (fill : IsAngularFilling U Γ B p s I) (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {x₀ : E3} (hx₀ : x₀ ∈ Γ) :
    IsConstantSpeedOrbit Γ K (fun v => Φ v x₀) ‖K x₀‖ := by
  have act := core.extended.action
  have hU : x₀ ∈ U := fill.axis.1 hx₀
  have hmem : ∀ v, Φ v x₀ ∈ Γ := fun v => by
    rw [← core.orbit x₀ hx₀]
    exact Set.mem_range_self v
  have hvel : ∀ v, HasDerivAt (fun w => Φ w x₀) (K (Φ v x₀)) v := act.velocity x₀ hU
  have hderiv : deriv (fun w => Φ w x₀) = fun v => K (Φ v x₀) :=
    funext fun v => (hvel v).deriv
  have hcont : Continuous (fun w => Φ w x₀) :=
    continuous_iff_continuousAt.mpr fun v => (hvel v).continuousAt
  have hKcont : Continuous (fun v => K (Φ v x₀)) :=
    act.generator_smooth.continuousOn.comp_continuous hcont fun v => fill.axis.1 (hmem v)
  have hfix : Φ (2 * Real.pi) x₀ = x₀ := (act.free x₀ hU _).mpr ⟨1, by simp⟩
  refine ⟨⟨Real.two_pi_pos, ?_, ?_, ?_, ?_⟩, core.orbit x₀ hx₀, fun v => (hvel v).deriv, ?_⟩
  · intro v
    show Φ (v + 2 * Real.pi) x₀ = Φ v x₀
    rw [act.add x₀ hU, hfix]
  · rw [contDiff_one_iff_deriv, hderiv]
    exact ⟨fun v => (hvel v).differentiableAt, hKcont⟩
  · intro v hv w hw hvw
    have hy : Φ w x₀ ∈ U := fill.axis.1 (hmem w)
    have hret : Φ (v - w) (Φ w x₀) = Φ w x₀ := by
      rw [← act.add x₀ hU, sub_add_cancel]
      exact hvw
    obtain ⟨k, hk⟩ := (act.free _ hy _).mp hret
    rw [sub_zero] at hk
    have hpi := Real.pi_pos
    have hlt : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      rw [← hk]; linarith [hv.1, hv.2, hw.1, hw.2]
    have hgt : (-1) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
      rw [← hk]; linarith [hv.1, hv.2, hw.1, hw.2]
    have h1 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right hlt (by positivity)
    have h2 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right hgt (by positivity)
    have hk0 : k = 0 := by
      have : k < 1 := by exact_mod_cast h1
      have : -1 < k := by exact_mod_cast h2
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hk
    exact sub_eq_zero.mp hk
  · intro v
    rw [hderiv]
    exact act.nonzero _ (fill.axis.1 (hmem v))
  · intro v
    rw [(hvel v).deriv]
    have h1 := norm_sq_generator_on_core core (hmem v)
    have h2 := norm_sq_generator_on_core core hx₀
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

/-- `ClosedFrenetCircle` orients the circle: the generator on the core is one of the two unit
rotations. -/
public theorem core_orientation (close : ClosedFrenetCircle)
    {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (fill : IsAngularFilling U Γ B p s I) (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (circle : IsAxisCircle Γ o e r) :
    ∃ n : E3, (n = e ∨ n = -e) ∧ Set.EqOn K (rotationField o n) Γ := by
  obtain ⟨γ, L, _, image, _⟩ := fill.axis.2
  have hx₀ : γ 0 ∈ Γ := image ▸ Set.mem_range_self 0
  obtain ⟨_, n, ⟨sign, eq⟩, _⟩ :=
    close.2 Γ o e r circle K _ _ (coreOrbit_isConstantSpeedOrbit fill core hx₀)
  exact ⟨n, sign, fun x hx => eq x hx⟩

/-- The pairing is positive on every level below some cutoff. -/
public theorem exists_pairing_pos {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (fill : IsAngularFilling U Γ B p s I) (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    ∃ t ∈ I, ∀ τ ∈ I, τ < t → 0 < A τ := by
  have hcont : ContinuousOn (angularPairing B K) U :=
    fill.equilibrium.field_smooth.continuousOn.inner
      core.extended.action.generator_smooth.continuousOn
  have hW : IsOpen (U ∩ angularPairing B K ⁻¹' Set.Ioi 0) :=
    hcont.isOpen_inter_preimage fill.equilibrium.isOpen isOpen_Ioi
  have hΓ : Γ ⊆ U ∩ angularPairing B K ⁻¹' Set.Ioi 0 := fun x hx =>
    ⟨fill.axis.1 hx, by
      show 0 < angularPairing B K x
      rw [core.pairing x hx]; exact core.pairing_pos⟩
  obtain ⟨t, ht, sub⟩ := fill.shrinking _ hW hΓ
  refine ⟨t, ht, fun τ hτ hlt => ?_⟩
  rw [← fill.label.image_eq] at hτ
  obtain ⟨x, hx, rfl⟩ := hτ
  have hin : x ∈ inside U Γ s t := Or.inr ⟨hx, hlt.le⟩
  have hpos : 0 < angularPairing B K x := (sub hin).2
  rwa [core.extended.regular.pairing x hx] at hpos

end QS
