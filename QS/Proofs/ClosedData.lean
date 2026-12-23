module

public import QS.Proofs.AnalyticRigidityReduction

/-! # The data of the case of closed field lines (steps C1 to C4)

The structure `ClosedData` collects what steps C3 to C5 use about an
analytic equilibrium whose field lines are all closed and which is
quasisymmetric on an interval `I` of surfaces: the period `T`, the Fourier
coefficients `c l` of the squared strength along the lines, and their
properties. It is proved in `ClosedTransverse.data`.

An invariant (`Inv`) is an analytic function on the solid that is constant
on each flux surface with label in `I`.
-/

@[expose] public section

namespace QS.Analytic
open Set JointBoozer
/-- An invariant: an analytic function on the solid that is constant on each
flux surface with label in the interval `I` (step C1.6). -/
def Inv (U Γ : Set E3) (s : E3 → ℝ) (I : Set ℝ) (f : E3 → ℝ) : Prop :=
  AnalyticOnNhd ℝ f U ∧ ∀ t ∈ I, ∀ x ∈ leaf (U \ Γ) s t, ∀ y ∈ leaf (U \ Γ) s t, f x = f y

/-- What the construction of the inner filling uses. All lines are closed,
the field is quasisymmetric over `I`, and `Y(F) ≠ 0` somewhere on each
surface of `I`. `T` is the period and `c l` the Fourier coefficients.

* `period`, `weight`: `T` and `|c l|²` are invariants.
* `along`: `c l` rotates at the rate `2πl/T` along `Y`.
* `propagate`: on a closed line where `c l = 0`, `dc l` vanishes at every
  point or at none.
* `tangent`, `parallel`: invariants are constant on lines, and the
  gradients of two invariants are parallel.
* `kill`: on a compact connected level of a regular function with tangent
  current, a frame field that annihilates `F` annihilates every `c l`
  (step C1.4).
* `flat`: where the differentials of all invariants and of all `c l`,
  `l > 0`, vanish, `∇p = 0` and `∇F = 0`.
* `transverse`: the field `Z` of steps C4.1 to C4.3 for a closed line on
  which the differentials of all invariants vanish and `c n ≠ 0`. -/
structure ClosedData (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ)
    (I : Set ℝ) (T : E3 → ℝ) (c : ℤ → E3 → ℂ) : Prop where
  eq : IsNestedEquilibrium U Γ B p s
  an : AnalyticOnNhd ℝ B U
  closed : ∀ x ∈ U, OnClosedLine U B x
  band : IsBandInterval (s '' (U \ Γ)) I
  qs : ∀ t ∈ I, IsQuasisymmetricOn (leaf (U \ Γ) s t) B s
  varying : ∀ t ∈ I, ∃ x ∈ leaf (U \ Γ) s t, slope B s (1,0) x ≠ 0
  period : Inv U Γ s I T
  pos : ∀ x ∈ U, 0 < T x
  coeff : ∀ l, AnalyticOnNhd ℝ (c l) U
  weight : ∀ l, Inv U Γ s I (fun x => ‖c l x‖ ^ 2)
  along : ∀ l, ∀ x ∈ U, fderiv ℝ (c l) x (B x) =
    (2 * Real.pi * (l : ℝ) / T x * ‖B x‖ ^ 2 : ℝ) • (Complex.I * c l x)
  propagate : ∀ l, ∀ L, IsMagneticAxis U L B → ∀ x ∈ L, c l x = 0 →
    fderiv ℝ (c l) x ≠ 0 → ∀ y ∈ L, fderiv ℝ (c l) y ≠ 0
  tangent : ∀ f, Inv U Γ s I f → ∀ x ∈ U, inner ℝ (B x) (gradient f x) = 0
  parallel : ∀ f g, Inv U Γ s I f → Inv U Γ s I g →
    ∀ x ∈ U, cross (gradient f x) (gradient g x) = 0
  kill : ∀ V m t, V ⊆ U → FrameHyp V B m →
    IsCompact (leaf V m t) → IsConnected (leaf V m t) →
    (∀ x ∈ leaf V m t, inner ℝ (curl B x) (gradient m x) = 0) →
    ∀ v : ℝ × ℝ, (∀ x ∈ leaf V m t, slope B m v x = 0) →
    ∀ l, ∀ x ∈ leaf V m t, fderiv ℝ (c l) x (frameField B m v.1 v.2 x) = 0
  flat : ∀ x ∈ U, (∀ f, Inv U Γ s I f → fderiv ℝ f x = 0) →
    (∀ l : ℤ, 0 < l → fderiv ℝ (c l) x = 0) → gradient p x = 0 ∧ gradient (fun y => ‖B y‖ ^ 2) x = 0
  transverse : ∀ L, IsMagneticAxis U L B →
    (∀ x ∈ L, ∀ f, Inv U Γ s I f → fderiv ℝ f x = 0) →
    (∀ x ∈ L, ∀ l : ℤ, 0 < l → c l x = 0 → fderiv ℝ (c l) x = 0) →
    ∀ n : ℤ, 0 < n → (∀ x ∈ L, c n x ≠ 0) →
    ∃ Z : E3 → E3, AnalyticOnNhd ℝ Z {x | x ∈ U ∧ c n x ≠ 0} ∧
      (∀ x ∈ L, Z x ≠ 0 ∧ inner ℝ (B x) (Z x) = 0) ∧
      ∀ V m t, V ⊆ U → FrameHyp V B m → (∀ x ∈ leaf V m t, c n x ≠ 0) →
        ∀ v : ℝ × ℝ, v ≠ 0 →
        (∀ x ∈ leaf V m t, fderiv ℝ (c n) x (frameField B m v.1 v.2 x) = 0) →
        ∃ a : ℝ, ∀ x ∈ leaf V m t, inner ℝ (Z x) (gradient m x) = a

end QS.Analytic
