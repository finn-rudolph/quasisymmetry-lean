module

public import QS.Proofs.FlatFrontierComponents
public import QS.Statements.IsodynamicJoinGeometry
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! The row coefficients are defined for all real trial slopes on a full collar. The equations
only apply on the matching open component. The observation bases are arbitrary fixed meridian
parameters, so the two transverse derivatives there follow the flow of X. -/

@[expose] public section

namespace QS.FlatCollar

open Set
open scoped ContDiff

noncomputable section

/-- The complex frequency scale μ. -/
def modeMu (r : ℝ) (n : ℤ) : ℂ := slopeNorm r * (Complex.I * n)

/-- In the scaled homogeneous variables, `λ² = i n` with `i` the imaginary unit. -/
def modeRoot (n : ℤ) : ℂ := (Complex.I * n) ^ (1 / 2 : ℂ)

/-- Scalar components in the reference chart. -/
def fieldMode (d : FlatCollar) (g : E3 → ℝ) : Modes := modesOf fun z => (g (d.χ z) : ℂ)

/-- The scaled six-vector U. Here s = Xu - c B₀ Dd. -/
def obsU (d : FlatCollar) (G : E3 → E3) (n : ℤ) (y : ℝ × ℝ) : Fin 6 → ℂ :=
  let f := d.frame
  let v := d.departure
  let l := modeRoot n
  let x := d.base y
  let D := Complex.I * n
  let dn := d.fieldMode (f.d v) n
  let un := d.fieldMode (f.u v) n
  let e := d.chartT dn y + d.omega y * D * dn y
  let s := chartX un y - (f.ℓ x / f.ρ x ^ 2 : ℝ) * D * dn y
  ![d.fieldMode (f.y v) n y, dn y / l, un y / l, e / l ^ 2, s / l ^ 3,
    d.sourceMode G n y / l]

/-- The scaled source jet V. -/
def obsV (d : FlatCollar) (G : E3 → E3) (r : ℝ) (n : ℤ) (y : ℝ × ℝ) : Fin 3 → ℂ :=
  let σ := d.sigmaMode G n
  ![σ y, chartX σ y / modeMu r n, chartX (chartX σ) y / modeMu r n ^ 2]

/-- Phase difference relative to a base m₀. -/
def phaseDiff (θ γ : ℝ × ℝ → ℝ) (r m m₀ ψ : ℝ) :=
  phase θ γ r (ψ, m) - phase θ γ r (ψ, m₀)

/-- 𝒥 in exact-phase form. -/
def phaseShift (θ γ : ℝ × ℝ → ℝ) (r m m₀ ψ : ℝ) :=
  deriv (phaseDiff θ γ r m m₀) ψ / slopeNorm r

/-- Exact triangular transfer matrix. -/
def obsR (θ γ : ℝ × ℝ → ℝ) (r : ℝ) (n : ℤ) (m m₀ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let j : ℂ := phaseShift θ γ r m m₀ ψ
  let e : ℂ := Complex.ofReal (deriv (deriv (phaseDiff θ γ r m m₀)) ψ) / (modeMu r n * slopeNorm r)
  !![1, 0, 0; -j, 1, 0; j ^ 2 - e, -2*j, 1]

/-- The leading observation row, before transfer to the base. -/
def obsLeading (d : FlatCollar) (θ γ : ℝ × ℝ → ℝ) (i : ℕ) (r : ℝ)
    (y : ℝ × ℝ) : Fin 3 → ℂ :=
  let x := d.base y
  let Qc := (1 + d.frame.η x) / (2 * d.frame.ℓ x)
  let a : ℂ := ((-d.phaseCoeff θ γ r y / slopeNorm r) ^ i * Qc : ℝ)
  ![a * (d.phaseG θ γ r y / slopeNorm r ^ 2 : ℝ), 0, a]

end

/-- Seven raw reduced rows. -/
structure ObservationRows where
  A : Fin 7 → ℤ → ℝ × ℝ → Fin 6 → ℂ
  B : Fin 7 → ℝ → ℤ → ℝ × ℝ → Fin 3 → ℂ

/-- Reduced observation system with the component-wise residual and the leading observation row. -/
structure Reduced (d : FlatCollar) (ε₀ : ℝ) (G : E3 → E3) (k' : ℤ × ℤ)
    (θ γ : ℝ × ℝ → ℝ) (W : ObservationRows) : Prop where
  eqn : d.ModeBoundOn 2 {p | ∃ J r, d.IsSlopeComponent ε₀ k' J r ∧ ∃ i,
    p = (J, fun n y => W.A i n y ⬝ᵥ d.obsU G n y + W.B i r n y ⬝ᵥ d.obsV G r n y)}
  bounds : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 7) (n : ℤ), n ≠ 0 → ∀ r : ℝ,
    ∀ y : ℝ × ℝ, y.1 ∈ Icc 0 ε₀ →
    ContDiffAt ℝ ∞ (W.A i n) y ∧ ContDiffAt ℝ ∞ (W.B i r n) y ∧
    ∀ a ≤ j,
      ‖iteratedFDeriv ℝ a (W.A i n) y‖ ≤ C * Real.sqrt |(n : ℝ)| ^ (max 5 (i.val + 4)) ∧
      ‖iteratedFDeriv ℝ a (fun z k => W.B i r n z k / modeMu r n ^ (i.val + 2) -
        d.obsLeading θ γ i.val r z k) y‖ ≤ C / (Real.sqrt |(n : ℝ)| * slopeNorm r)

end QS.FlatCollar
