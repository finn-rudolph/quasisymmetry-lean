module

public import QS.Statements.RegularAngularAction
public import QS.Statements.CoreActionExtension
public import QS.Statements.PrimitiveRanks
public import QS.Statements.ZeroHessianCircle
public import QS.Statements.RankOneCircle
public import QS.Statements.DefiniteCircle
public import QS.Statements.CircleRotation
public import QS.Statements.PropagateRotation
public import QS.Statements.AngularRigidity
import QS.Proofs.PropagateCore
import QS.Proofs.PropagateFlow
import QS.Proofs.CoreRotationBasics
import QS.Proofs.AngularAssemblyAxis

/-! Assembly of `AngularRigidity` from eight intermediate results.

* `coreData` uses `RegularAngularAction` on the punctured band and applies `CoreActionExtension`.
* `axisCircle` uses `PrimitiveRanks` to select `ZeroHessianCircle`, `RankOneCircle` or
  `DefiniteCircle`.
* In `localThenPropagate`, `CircleRotation` gives a signed normal `n = ±e` with `K = R` on `Γ`
  and every level below a cutoff. `PropagateRotation` carries the same rotation to every level of
  `I`.
* `rotation` identifies the action on `U` with the rotation by `flow_eq_rotatePoint`, including
  on the axis.
* `strong` retains this identification on the whole solid. `AngularRigidity.proof` uses
  `angularRigidity_of_parts` for the circle and symmetry conclusions. -/

public section

namespace QS

namespace AngularAssembly

/-- Every angular filling carries oriented core data. -/
theorem coreData (action : RegularAngularAction) (extension : CoreActionExtension)
    {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I) :
    ∃ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ : ℝ),
      HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ := by
  obtain ⟨Φ, K, Ψ, A, a, act, -⟩ := action _ _ _ _ _ fill.isRegularBand fill.angular
  obtain ⟨ε, Φ', K', Ψ', F₀, A₀, Ψ₀, -, -, -, -, core, -⟩ :=
    extension _ _ _ _ _ _ fill _ _ _ _ _ act
  exact ⟨Φ', K', Ψ', _, _, F₀, A₀, Ψ₀, core⟩

/-- For any core data, the three Hessian ranks all give a circle. -/
theorem axisCircle (ranks : PrimitiveRanks) (zero : ZeroHessianCircle) (one : RankOneCircle)
    (two : DefiniteCircle)
    {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    ∃ (o e : E3) (r : ℝ), IsAxisCircle Γ o e r := by
  obtain ⟨-, -, d, σ, sig, -, -⟩ := ranks _ _ _ _ _ _ fill _ _ _ _ _ _ _ _ core
  rcases sig.cases with rfl | rfl | rfl
  · obtain ⟨-, o, e, κ, -, -, circle, -⟩ := zero _ _ _ _ _ _ fill _ _ _ _ _ _ _ _ _ core sig
    exact ⟨o, e, _, circle⟩
  · obtain ⟨o, e, κ, -, -, circle, -⟩ := one _ _ _ _ _ _ fill _ _ _ _ _ _ _ _ _ core sig
    exact ⟨o, e, _, circle⟩
  · obtain ⟨o, e, κ, -, -, circle, -⟩ := two _ _ _ _ _ _ fill _ _ _ _ _ _ _ _ _ core sig
    exact ⟨o, e, _, circle⟩

/-- Choose a signed normal `n = ±e` of the given circle. The action agrees with its rotation on `Γ`
and on every level of `I`, giving the symmetry of the band. -/
theorem localThenPropagate (localRotation : CircleRotation) (propagate : PropagateRotation)
    {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (circle : IsAxisCircle Γ o e r) :
    ∃ n : E3, (n = e ∨ n = -e) ∧ IsAxisCircle Γ o n r ∧ Set.EqOn K (rotationField o n) Γ ∧
      MatchesRotationOn (U \ Γ) s I K o n ∧ IsRotationSymmetry (U \ Γ) ∅ B s I o n := by
  obtain ⟨n, sign, t₀, -, interval, -, axis, shell⟩ :=
    localRotation _ _ _ _ _ _ fill _ _ _ _ _ _ _ _ core o e r circle
  have oriented : IsAxisCircle Γ o n r := by
    rcases sign with rfl | rfl
    · exact circle
    · exact circle.neg
  exact ⟨n, sign, oriented, axis, propagate _ _ _ _ _ fill.isRegularBand fill.angular
    _ _ _ _ _ core.extended.regular o n oriented.1 _ interval shell⟩

/-- `K = R` on `Γ` and on every level of `I` is `K = R` on the whole solid. -/
theorem eqOn_solid {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I) {K : E3 → E3} {o n : E3}
    (axis : Set.EqOn K (rotationField o n) Γ) (full : MatchesRotationOn (U \ Γ) s I K o n) :
    Set.EqOn K (rotationField o n) U := by
  intro x hx
  by_cases hΓ : x ∈ Γ
  · exact axis hΓ
  · have hv : x ∈ U \ Γ := ⟨hx, hΓ⟩
    exact full (s x) (fill.label.image_eq ▸ Set.mem_image_of_mem s hv) ⟨hv, rfl⟩

/-- With `K = R` on all of `U` the action on `U` is the rotation
(`flow_eq_rotatePoint`), which preserves `U`, the field on `U` (`field_invariant` of
the core data, `Γ` included) and every level. The axis symmetry follows. -/
theorem rotation (localRotation : CircleRotation) (propagate : PropagateRotation)
    {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (circle : IsAxisCircle Γ o e r) :
    ∃ n : E3, (n = e ∨ n = -e) ∧ IsAxisCircle Γ o n r ∧
      Set.EqOn K (rotationField o n) U ∧ (∀ x ∈ U, ∀ v, Φ v x = rotatePoint o n v x) ∧
      IsRotationSymmetry U Γ B s I o n ∧ ∀ v, rotatePoint o n v '' Γ = Γ := by
  obtain ⟨n, sign, oriented, axis, full, -⟩ :=
    localThenPropagate localRotation propagate fill core circle
  have hK := eqOn_solid fill axis full
  have flow := flow_eq_rotatePoint core.extended.action oriented.1 hK
  exact ⟨n, sign, oriented, hK, flow, isRotationSymmetry_of_core fill.equilibrium.isOpen core
    oriented.1 hK, image_axis core fill.axis.1 (fun x hx => flow x (fill.axis.1 hx))⟩

/-- The stronger form of `AngularRigidity` identifies the action on the entire solid. -/
theorem strong (action : RegularAngularAction) (extension : CoreActionExtension)
    (ranks : PrimitiveRanks) (zero : ZeroHessianCircle) (one : RankOneCircle)
    (two : DefiniteCircle) (localRotation : CircleRotation) (propagate : PropagateRotation)
    {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I) :
    ∃ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ : ℝ),
      HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ ∧
      ∃ (o e : E3) (r : ℝ), IsAxisCircle Γ o e r ∧
        Set.EqOn K (rotationField o e) U ∧ (∀ x ∈ U, ∀ v, Φ v x = rotatePoint o e v x) ∧
        IsRotationSymmetry U Γ B s I o e ∧ ∀ v, rotatePoint o e v '' Γ = Γ := by
  obtain ⟨Φ, K, Ψ, A, a, F₀, A₀, Ψ₀, core⟩ := coreData action extension fill
  obtain ⟨o, e, r, circle⟩ := axisCircle ranks zero one two fill core
  obtain ⟨n, -, oriented, rest⟩ := rotation localRotation propagate fill core circle
  exact ⟨Φ, K, Ψ, A, a, F₀, A₀, Ψ₀, core, o, n, r, oriented, rest⟩

end AngularAssembly

/-- The eight results on the action, the core and the propagation of rotations imply
`AngularRigidity`. -/
theorem angularRigidity_of_parts (action : RegularAngularAction)
    (extension : CoreActionExtension) (ranks : PrimitiveRanks) (zero : ZeroHessianCircle)
    (one : RankOneCircle) (two : DefiniteCircle) (localRotation : CircleRotation)
    (propagate : PropagateRotation) : AngularRigidity := by
  intro U Γ B p s I fill
  obtain ⟨-, -, -, -, -, -, -, -, -, o, e, r, circle, -, -, symm, -⟩ :=
    AngularAssembly.strong action extension ranks zero one two localRotation propagate fill
  exact ⟨o, e, r, circle, symm⟩

end QS
