module

public import QS.Proofs.CoreFormalInput
public import QS.Defs.CoreAction
public import QS.Defs.Frenet
import QS.Statements.ClosedFrenetCircle
import QS.Proofs.ClosedFrenetCircle
import QS.Statements.AngularDefect
import QS.Proofs.AngularDefect
import QS.Proofs.CoreRotationBasics
public import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The geometric first steps of `FormalRotation`.

* `CoreFormal.orbit_isConstantSpeedOrbit`, `CoreFormal.orientation`: the action orbit through
  a core point has constant speed and least period `2π`; with the second part of
  `ClosedFrenetCircle` it selects one normal `n = ±e` with `K = n × (x − o)` on `Γ`. The same
  orbit argument occurs in `QS.Proofs.CircleTubeOrbit`.
* `CoreFormal.strain_eq`: the strain identity follows from `ℒ_K B♭ = −h dΨ` and `[K, B] = 0`,
  since the rotation is a Killing field.
* `CoreFormal.input_of_core`: every angular filling with core data and a circular axis gives the
  abstract input of `QS/Proofs/CoreFormalInput.lean`, with `h = currentDefect B Φ`.
  No density assumption is needed since `AngularDefect` gives `ℒ_K B♭ = −h dΨ` on all of `U`. -/

namespace QS

namespace CoreFormal

open scoped ContDiff

/-- On the core the squared speed of the generator is `A₀² / F₀`. -/
theorem norm_sq_generator_core {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) {x : E3} (hx : x ∈ Γ) :
    ‖K x‖ ^ 2 = A₀ / F₀ * A₀ := by
  have hp : inner ℝ (B x) (K x) = A₀ := core.pairing x hx
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 1 [core.generator x hx]
  rw [real_inner_smul_left, hp]

/-- The action orbit through a core point has constant speed and least period 2π. -/
public theorem orbit_isConstantSpeedOrbit {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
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
    have h1 := norm_sq_generator_core core (hmem v)
    have h2 := norm_sq_generator_core core hx₀
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

/-- `ClosedFrenetCircle` orients the circle: the generator on the core is one of the two unit
rotations. -/
public theorem orientation {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (fill : IsAngularFilling U Γ B p s I) (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (circle : IsAxisCircle Γ o e r) :
    ∃ n : E3, (n = e ∨ n = -e) ∧ ∀ x ∈ Γ, K x = rotationField o n x := by
  obtain ⟨γ, L, _, image, _⟩ := fill.axis.2
  have hx₀ : γ 0 ∈ Γ := image ▸ Set.mem_range_self 0
  obtain ⟨_, n, ⟨sign, eq⟩, _⟩ :=
    ClosedFrenetCircle.proof.2 Γ o e r circle K _ _ (orbit_isConstantSpeedOrbit fill core hx₀)
  exact ⟨n, sign, fun x hx => eq x hx⟩

/-- The cross product with a fixed vector, as a continuous linear map. -/
@[expose] public noncomputable def crossL (n : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := cross n
      map_add' := cross_add_right' n
      map_smul' := fun c v => cross_smul_right' c n v }

public theorem crossL_apply (n v : E3) : crossL n v = cross n v := by
  simp [crossL]

/-- The unit rotation is affine with linear part `n × ·`. -/
public theorem hasFDerivAt_rotationField (o n x : E3) :
    HasFDerivAt (rotationField o n) (crossL n) x := by
  have h : rotationField o n = fun y => crossL n y - crossL n o := by
    funext y
    simp only [rotationField, crossL_apply, cross_sub_right']
  rw [h]
  exact (crossL n).hasFDerivAt.sub_const _

/-- The linear part of the rotation is antisymmetric. -/
theorem inner_cross_add_inner_cross (n v w : E3) :
    inner ℝ (cross n v) w + inner ℝ v (cross n w) = 0 := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- With `[K, B] = 0` and `ℒ_K B♭ = −h dΨ`, the strain of `K − R`
paired with `B` is `−h dΨ`, since the rotation `R` is a Killing field. -/
public theorem strain_eq {B K : E3 → E3} {Ψ h : E3 → ℝ} {o n x : E3}
    (hK : DifferentiableAt ℝ K x) (hc : VectorField.lieBracket ℝ K B x = 0)
    (hl : ∀ w, lieMagneticForm B K x w = -h x * fderiv ℝ Ψ x w) (w : E3) :
    inner ℝ (fderiv ℝ (K - rotationField o n) x (B x)) w +
      inner ℝ (B x) (fderiv ℝ (K - rotationField o n) x w) = -h x * fderiv ℝ Ψ x w := by
  have hd : fderiv ℝ (K - rotationField o n) x = fderiv ℝ K x - crossL n :=
    (hK.hasFDerivAt.sub (hasFDerivAt_rotationField o n x)).fderiv
  have hBK : fderiv ℝ B x (K x) = fderiv ℝ K x (B x) := sub_eq_zero.mp hc
  rw [hd, ← hl w, lieMagneticForm, hBK]
  simp only [sub_apply, crossL_apply, inner_sub_left, inner_sub_right]
  linarith [inner_cross_add_inner_cross n (B x) w]

/-- Every angular filling with core data and a circular axis gives the abstract input of the
all-orders argument, for one of the two normals and the scalar defect of `AngularDefect`. -/
public theorem input_of_core {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (fill : IsAngularFilling U Γ B p s I) (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (circle : IsAxisCircle Γ o e r) :
    ∃ n : E3, (n = e ∨ n = -e) ∧ Input U Γ o n r B K Ψ (currentDefect B Φ) Φ := by
  obtain ⟨n, sign, value⟩ := orientation fill core circle
  have hcirc : IsAxisCircle Γ o n r := by
    rcases sign with rfl | rfl
    · exact circle
    · exact circle.neg
  obtain ⟨ids, onCore⟩ := AngularDefect.proof.2 U Γ B p s I fill Φ K Ψ A a core.extended
  have hU := fill.equilibrium.isOpen
  have hF₀ : 0 < F₀ := core.axial.positive
  have hA₀ : 0 < A₀ := core.pairing_pos
  refine ⟨n, sign, ⟨hU, hcirc, fill.axis.1, fill.equilibrium.field_smooth,
    fill.equilibrium.solenoidal, core.extended.action, core.commute, core.solenoidal,
    core.extended.primitive, ids.defect_smooth, ?_, ids.defect_transport, ids.defect_mean, value,
    ⟨F₀ / A₀, by positivity, ?_⟩, fun x hx => (onCore x hx).1, ?_⟩⟩
  · intro x hx w
    exact strain_eq
      ((core.extended.action.generator_smooth.contDiffAt (hU.mem_nhds hx)).differentiableAt
        (by simp))
      (core.commute x hx) (ids.lie_eq x hx) w
  · intro x hx
    rw [core.generator x hx, smul_smul, div_mul_div_comm, mul_comm F₀ A₀,
      div_self (by positivity), one_smul]
  · intro x hx v
    rw [← core.orbit x hx]
    exact Set.mem_range_self v

end CoreFormal

end QS
