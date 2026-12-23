module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Definitions for the first factor of the angular determinant

In the calculation for `ZeroPairingJoin`, rows act on the right by `C ↦ C M`. In the columns
`(y, d, u, e)` the fast block `M_f` gives `y' = β d + a u`, `d' = e`, `u' = B y`,
`e' = a B d + J u`, with `a = A χ` and `B = B_0`. See `QS/Lib/AngularDetKrylov.lean` for the
determinant calculation.
-/

@[expose] public section

namespace QS.AngularDet

open Matrix

variable {R : Type*} [CommRing R]

/-- The fast block `M_f` in the columns `(y, d, u, e)`, acting on rows on the right. -/
def fastBlock (β a B J : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, β, a, 0;
     0, 0, 0, 1;
     B, 0, 0, 0;
     0, a * B, J, 0]

/-- A row supported on the `(d, u)` columns. -/
def duRow (x z : R) : Fin 4 → R := ![0, x, z, 0]

/-- A row supported on the `(y, e)` columns. -/
def yeRow (p q : R) : Fin 4 → R := ![p, 0, 0, q]

/-- The quadratic form `Q(x, z) = J x^2 - β B z^2`: the `2 × 2` Krylov determinant of `M_f^2` on `(d, u)`. -/
def krylovQuad (β B J x z : R) : R := J * x ^ 2 - β * B * z ^ 2

/-- `Δ = β J - a^2 B`. -/
def fastDelta (β a B J : R) : R := β * J - a ^ 2 * B

/-- The matrix with rows `L M^(s+i)`, `i = 0, 1, 2, 3`. -/
def shiftedKrylov (M : Matrix (Fin 4) (Fin 4) R) (L : Fin 4 → R) (s : ℕ) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i => L ᵥ* M ^ (s + (i : ℕ))

/-- The first fast row is `L_f = -4 (f B Ŝ (β, a) + m (a B, J))` on `(d, u)`. -/
def firstRow (β a B J f S m : R) : Fin 4 → R :=
  duRow (-4 * (f * B * S * β + m * (a * B))) (-4 * (f * B * S * a + m * J))

end QS.AngularDet
