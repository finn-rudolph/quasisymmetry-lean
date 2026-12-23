module

public import QS.Proofs.CoreZeroElimSeventh

/-!
# Pressure elimination at a zero-Hessian core

The proof uses dual tests for the amplitude equation. All estimates are on neighborhoods of
the entire core. The first argument of an `F` fixes the rotation used for the two variations.
Every differential operator acts on the second argument only.

* `Order`, `Natural` and `Gradient` define the lower rows and assemble the
  quantitative conclusion. `Lag b 14` charges an order-15 derivative only
  with an O(size) factor. Differentiating such a term is permitted to lose
  this factor on the lower derivative. `Frame` and `Shear` verify covariance
  and the geometric bounds, including the one-form slot.
* The calculation with fixed directions identifies the actual degree-16 projection. `Leibniz`,
  `Test` and `Harmonic` move derivatives onto slots and coefficients and reduce the remaining
  tests with fixed directions by the transverse Laplacian. See `Layer` in the proof of the
  reduction at degrees 15, 16 and 17.
* `System`, `Sixth` and `Seventh` are the equations before prolongation.
  `Contract` extracts and solves the five successive relations without
  dividing by the shear. `Transport` uses the real pressure variation
  to control arbitrary Cartesian derivatives and the undivided angular
  term. Together these give `result`.
* The moving component equations start in `Components`. `Calculus` through
  `Second` derive both Laplacians. The normal derivative of the curvature
  coefficient in `Core` and the longitudinal projections both contribute
  to the diagonal in `Sixth`. The remaining modules differentiate this
  equation once more, tracking which coefficients vanish on the core.
-/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Main

/-! Assemble the magnetic equations and the two pressure rows on a neighborhood of the core. -/

variable {b : Background} {W : Set E3}

theorem systemData (s : VanBlock b) : System b :=
  ⟨(magU b).up (by decide), (magZ b).up (by decide),
    (magV b).up (by decide), (magW b).up (by decide),
    (divU b).up (by decide), (divV b).up (by decide),
    (lapZU b).up (by decide), lapD s,
    _,_, (natOff₁ b).up (by decide), (natOff₂ b).up (by decide), Dphi b⟩

theorem eliminate (hw : b.Ready W) (hs : b.SmallFit W) :
    ∃ V, V ⊆ W ∧ IsOpen V ∧ b.Γ ⊆ V ∧ ∃ w, b.Elimination V w :=
  result hw hs (systemData (vanBlock hw hs)) (sixth hw hs) (seventh hw hs)

end Main

end
end QS.CoreZero.Elim
