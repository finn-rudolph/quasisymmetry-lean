module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Definitions for the second-order analytic Cauchy problem on a cylinder, used by
`QS.CauchyKovalevskaya`. We work on the periodic cover with time first. The
functions need only satisfy the equation on an open strip. -/

@[expose] public section

namespace QS

open Filter Topology

namespace CK

noncomputable section

/-- The order is ((t,s), u, (uₜ,uₛ), (uₜₛ,uₛₛ)). -/
abbrev Args := (ℝ × ℝ) × ℝ × (ℝ × ℝ) × (ℝ × ℝ)

/-- Derivative in the first coordinate, time in normal form. -/
def d₁ (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ u q (1, 0)

/-- Derivative in the second coordinate, the periodic variable in normal form. -/
def d₂ (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ u q (0, 1)

/-- All the arguments of the equation except the unknown second time derivative. -/
def jet (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Args :=
  (q, u q, (d₁ u q, d₂ u q), (d₂ (d₁ u) q, d₂ (d₂ u) q))

/-- The jet prescribed by u(0,s) = g(s) and uₜ(0,s) = h(s). -/
def initialJet (g h : ℝ → ℝ) (s : ℝ) : Args :=
  ((0, s), g s, (h s, deriv g s), (deriv h s, deriv (deriv g) s))

/-- A two-sided open strip on the periodic cover. -/
def strip (δ : ℝ) : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Set.univ

/-- Joint analyticity of the right side is required only at the prescribed jets. -/
structure Data (L : ℝ) (F : Args → ℝ) (g h : ℝ → ℝ) : Prop where
  period_pos : 0 < L
  g_periodic : Function.Periodic g L
  h_periodic : Function.Periodic h L
  g_analytic : ∀ s, AnalyticAt ℝ g s
  h_analytic : ∀ s, AnalyticAt ℝ h s
  F_periodic : ∀ t s z p r, F ((t, s + L), z, p, r) = F ((t, s), z, p, r)
  F_analytic : ∀ s, AnalyticAt ℝ F (initialJet g h s)

/-- Analytic solution with both Cauchy data on the whole initial line. -/
structure Solution (F : Args → ℝ) (g h : ℝ → ℝ) (δ : ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  width : 0 < δ
  analytic : AnalyticOnNhd ℝ u (strip δ)
  equation : ∀ q ∈ strip δ, d₁ (d₁ u) q = F (jet u q)
  value : ∀ s, u (0, s) = g s
  velocity : ∀ s, d₁ u (0, s) = h s

/-- A rival solution may be given just near one point of the initial line. -/
def SolutionAt (F : Args → ℝ) (g h : ℝ → ℝ) (s : ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  AnalyticAt ℝ v (0, s) ∧
  (∀ᶠ q in 𝓝 ((0, s) : ℝ × ℝ), d₁ (d₁ v) q = F (jet v q)) ∧
  ∀ᶠ r in 𝓝 s, v (0, r) = g r ∧ d₁ v (0, r) = h r

/-- Periodicity on the solution domain. -/
def PeriodicOnStrip (L δ : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (-δ) δ, Function.Periodic (fun s => u (t, s)) L

end

end CK

end QS
