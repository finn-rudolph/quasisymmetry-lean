module

public import QS.Defs.FlatCollar
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform estimates on each shorter slab in terms of its own maximum departure.
Real functions are included in ℂ and vector functions are taken componentwise.
See `statements/FlatFrontierEstimates.md`. -/

@[expose] public section

namespace QS.FlatCollar

open scoped ContDiff

/-- Scalar functions of reference flux, meridian and azimuth. -/
abbrev Signal := ℝ × ℝ × ℝ → ℂ

/-- Sequences indexed by the azimuthal frequency, with the zero term ignored. -/
abbrev Modes := ℤ → ℝ × ℝ → ℂ

/-- Uniform slab bounds for a set of signals, k = 1 for 𝔏, k = 2 for 𝔔. -/
def Bound (d : FlatCollar) (k : ℝ) (S : Set Signal) : Prop :=
  (∃ η ∈ Set.Ioc 0 d.ε, ∀ f ∈ S, ∀ y ∈ strip η, ContDiffAt ℝ ∞ f y) ∧
  ∀ (j : ℕ) (γ : ℝ), 0 < γ → γ < 1 → γ < k →
    ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Set.Ioc 0 d.ε,
      ∀ τ ∈ Set.Ioc 0 η, ∀ f ∈ S, ∀ y ∈ strip τ, ∀ i ≤ j,
        ‖iteratedFDeriv ℝ i f y‖ ≤ C * d.F τ ^ (k - γ)

/-- Uniform mode bounds 𝔈ᵏ, including arbitrary polynomial weights. -/
def ModeBound (d : FlatCollar) (k : ℝ) (S : Set Modes) : Prop :=
  (∃ η ∈ Set.Ioc 0 d.ε, ∀ f ∈ S, ∀ n : ℤ, n ≠ 0 →
    ∀ y : ℝ × ℝ, y.1 ∈ Set.Icc 0 η → ContDiffAt ℝ ∞ (f n) y) ∧
  ∀ (a j : ℕ) (γ : ℝ), 0 < γ → γ < 1 → γ < k →
    ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Set.Ioc 0 d.ε,
      ∀ τ ∈ Set.Ioc 0 η, ∀ f ∈ S, ∀ n : ℤ, n ≠ 0 →
      ∀ y : ℝ × ℝ, y.1 ∈ Set.Icc 0 τ → ∀ i ≤ j,
        |(n : ℝ)| ^ a * ‖iteratedFDeriv ℝ i (f n) y‖ ≤ C * d.F τ ^ (k - γ)

/-- A single physical scalar in the corresponding slab class. -/
def ScalarBound (d : FlatCollar) (k : ℝ) (f : E3 → ℝ) : Prop :=
  d.Bound k {fun y => (f (d.χ y) : ℂ)}

/-- A physical vector in the corresponding slab class. -/
def VectorBound (d : FlatCollar) (k : ℝ) (f : E3 → E3) : Prop :=
  ∀ i : Fin 3, d.ScalarBound k (fun y => f y i)

/-- The azimuthal Fourier coefficients in the lifted periodic coordinate. -/
noncomputable def modesOf (f : Signal) : Modes :=
  fun n y => fourierCoeffOn Real.two_pi_pos (fun φ => f (y.1, y.2, φ)) n

/-- Rule 3. Smooth substitution in finitely many small real coordinates.
S gives a uniform family of possible scalar inputs. -/
def SmoothSubstitution (d : FlatCollar) : Prop :=
  ∀ (q : ℕ) (S : Set (ℝ × ℝ × ℝ → Fin q → ℝ)),
    (∀ i : Fin q, d.Bound 1 ((fun f y => (f y i : ℂ)) '' S)) →
    ∀ Ξ : (ℝ × ℝ × ℝ) × (Fin q → ℝ) → ℂ,
    (∃ δ : ℝ, 0 < δ ∧
      (∀ y ∈ strip d.ε, ∀ u, ‖u‖ ≤ δ → ContDiffAt ℝ ∞ Ξ (y, u)) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ strip d.ε, ∀ u, ‖u‖ ≤ δ →
        ‖iteratedFDeriv ℝ j Ξ (y, u)‖ ≤ C) →
    (∀ y ∈ strip d.ε, Ξ (y, 0) = 0) →
      let H : Set Signal := (fun f y => Ξ (y, f y)) '' S
      d.Bound 1 H ∧
      ((∀ y ∈ strip d.ε, fderiv ℝ (fun u => Ξ (y, u)) 0 = 0) → d.Bound 2 H)

/-- Rule 6. Only the displacement is small. The smoothness and derivative
bounds on the larger open set cover evaluations outside the shorter slab. -/
def DisplacedEvaluation (d : FlatCollar) : Prop :=
  ∀ (S : Set (E3 → ℂ)) (G : Set (E3 → E3)),
    d.Bound 1 ((fun f => f ∘ d.χ) '' S) →
    (∀ i : Fin 3, d.Bound 1 ((fun g y => ((g (d.χ y) i - d.χ y i : ℝ) : ℂ)) '' G)) →
    (∃ W : Set E3, IsOpen W ∧ d.slab d.ε ⊆ W ∧
      (∀ f ∈ S, ContDiffOn ℝ ∞ f W) ∧
      ∀ j : ℕ, ∃ C : ℝ, ∀ f ∈ S, ∀ y ∈ W, ‖iteratedFDeriv ℝ j f y‖ ≤ C) →
      d.Bound 2 (Set.image2 (fun f g y => f (g (d.χ y)) - f (d.χ y)) S G)

/-- The six closure rules for the error classes in `statements/FlatFrontierEstimates.md`. -/
structure ClosureRules (d : FlatCollar) : Prop where
  add : ∀ k : ℝ, k = 1 ∨ k = 2 → ∀ S T : Set Signal, d.Bound k S → d.Bound k T →
    d.Bound k (Set.image2 (· + ·) S T)
  coeff : ∀ k : ℝ, k = 1 ∨ k = 2 → ∀ S : Set Signal, d.Bound k S → ∀ b : Signal,
    (∀ y ∈ strip d.ε, ContDiffAt ℝ ∞ b y) →
    (∀ j : ℕ, ∃ C : ℝ, ∀ y ∈ strip d.ε, ‖iteratedFDeriv ℝ j b y‖ ≤ C) →
    d.Bound k ((fun f => b * f) '' S)
  diff : ∀ k : ℝ, k = 1 ∨ k = 2 → ∀ S : Set Signal, d.Bound k S → ∀ w : ℝ × ℝ × ℝ,
    d.Bound k ((fun f y => fderiv ℝ f y w) '' S)
  mode_add : ∀ k : ℝ, 0 < k → ∀ S T : Set Modes, d.ModeBound k S → d.ModeBound k T →
    d.ModeBound k (Set.image2 (· + ·) S T)
  mode_coeff : ∀ k : ℝ, 0 < k → ∀ S : Set Modes, d.ModeBound k S → ∀ b : ℝ × ℝ → ℂ,
    (∀ y : ℝ × ℝ, y.1 ∈ Set.Icc 0 d.ε → ContDiffAt ℝ ∞ b y) →
    (∀ j : ℕ, ∃ C : ℝ, ∀ y : ℝ × ℝ, y.1 ∈ Set.Icc 0 d.ε → ‖iteratedFDeriv ℝ j b y‖ ≤ C) →
    d.ModeBound k ((fun f n => b * f n) '' S)
  mode_diff : ∀ k : ℝ, 0 < k → ∀ S : Set Modes, d.ModeBound k S → ∀ w : ℝ × ℝ,
    d.ModeBound k ((fun f n y => fderiv ℝ (f n) y w) '' S)
  product : ∀ S T : Set Signal, d.Bound 1 S → d.Bound 1 T → d.Bound 2 (Set.image2 (· * ·) S T)
  weaken : ∀ S : Set Signal, d.Bound 2 S → d.Bound 1 S
  smooth : d.SmoothSubstitution
  modes : ∀ k : ℝ, k = 1 ∨ k = 2 → ∀ S : Set Signal, d.Bound k S →
    (∀ f ∈ S, ∀ r ∈ Set.Icc 0 d.ε, ∀ m : ℝ,
      Function.Periodic (fun φ => f (r, m, φ)) (2 * Real.pi)) →
    d.ModeBound k (modesOf '' S)
  polynomial : ∀ k : ℝ, 0 < k → ∀ S : Set Modes, d.ModeBound k S → ∀ a : ℝ,
    d.ModeBound k ((fun f n y => |(n : ℝ)| ^ a • f n y) '' S)
  displace : d.DisplacedEvaluation

end QS.FlatCollar
