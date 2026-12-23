module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Cartesian operations for the finite recursion in statements/PressureRows.md. -/

@[expose] public section

namespace QS

noncomputable section


namespace Pressure

/-- Binary polynomials, with real functions of arclength as coefficients. -/
abbrev Poly := MvPolynomial (Fin 2) (ℝ → ℝ)

def u : Poly := MvPolynomial.X 0
def v : Poly := MvPolynomial.X 1
def q : Poly := u ^ 2 + v ^ 2

def axial (f : ℝ → ℝ) : Poly := MvPolynomial.C f

def scalar (r : ℝ) : Poly := axial (fun _ => r)

/-- Ordinary coefficient of u^i v^j. -/
def coeff (f : Poly) (i j : ℕ) : ℝ → ℝ :=
  f.coeff (Finsupp.single 0 i + Finsupp.single 1 j)

def degreePart (f : Poly) (m : ℕ) : Poly := MvPolynomial.homogeneousComponent m f

def through (f : Poly) (m : ℕ) : Poly := ∑ i ∈ Finset.range (m + 1), degreePart f i

def du (f : Poly) : Poly := MvPolynomial.pderiv 0 f
def dv (f : Poly) : Poly := MvPolynomial.pderiv 1 f
def R (f : Poly) : Poly := u * dv f - v * du f

/-- Derivative in l on each coefficient. Used on open sets of smoothness. -/
def D (f : Poly) : Poly :=
  ∑ e ∈ f.support, MvPolynomial.monomial e (deriv (f.coeff e))

/-- Polynomial integral from 0 to v at fixed u. -/
def integralV (f : Poly) : Poly :=
  ∑ e ∈ f.support, MvPolynomial.monomial (e + Finsupp.single 1 1)
    (fun l => f.coeff e l / ((e 1 : ℝ) + 1))

end Pressure

end

end QS
