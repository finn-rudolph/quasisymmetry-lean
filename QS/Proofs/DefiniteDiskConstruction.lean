module

public import QS.Proofs.DefiniteDiskLocal
import QS.Proofs.DefiniteChartAssembly
import QS.Proofs.DefiniteDiskRotate
import QS.Proofs.DefiniteDiskChart
import QS.Proofs.DefiniteDiskTransverse
import QS.Proofs.DefiniteDiskOrient

/-! The local construction and the raw disk with its local covering data.

`exists_local_disk` gives the clauses of `IsBoozerChart` in the
original units with any longitudinal scale and orientation. The construction obtains the
following properties in separate steps.

* `g > 0` (freeness and a rescaling) or `S > 0` (from `B ≠ 0` and the axis):
  `exists_oriented_chart`;
* `w ≠ 0` (the definite Hessian of `PrimitiveRanks` on a smaller flux interval):
  `exists_local_chart`;
* the arclength, the strength row or the angular factor (a rescaling of `l`, `b = |B∘X|`,
  `I = 2hJ`): `isLocalDisk_normalized`;
* the normalization of `db(0)` (a rotation): `exists_linear`;
* the Jacobian, generator, primitive, sign, core, curvature, periodicity of `β`, or the
  smoothness and positivity of `b`: all derived in `DefiniteDiskLocal`;
* the complete small leaves: `DefiniteDiskLeaves`. -/

@[expose] public section

namespace QS.DefiniteDisk

open BoozerDisk

/-- The local construction of the Boozer chart in the original units.
Use the prescribed action with `g = 1`. In the rescaled Morse section the primitive is
`Ψ₀ + c |z|²/2`. The two angular corrections are made simultaneously in these coordinates.
The radial change uses the integral of the averaged flux density. -/
theorem exists_local_disk :
    ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
      IsAngularFilling U Γ B p s I →
        ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ ε : ℝ),
          HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
          HasPrimitiveSignature Γ K Ψ 2 ε →
            ∃ d : BoozerDisk, IsBoozerChart U Γ B p Φ d := by
  intro U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ ε hC hsig
  obtain ⟨x, X, c, G, P, hm⟩ := Chart.exists_morse_data hF hC hsig
  exact hm.chart hF hC

/-- The raw disk with its local covering data, from the local construction. -/
theorem exists_raw_core :
    ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
      IsAngularFilling U Γ B p s I →
        ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ ε : ℝ),
          HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
          HasPrimitiveSignature Γ K Ψ 2 ε →
            ∃ (κ : ℝ) (d : BoozerDisk), 0 < κ ∧ IsRawDisk U B p κ d ∧ RawCore Γ Φ K Ψ ε d := by
  intro U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ ε hC hsig
  obtain ⟨d₀, h₀⟩ := exists_local_disk U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ ε hC hsig
  obtain ⟨d₁, h₁⟩ := exists_oriented_chart hF hC h₀
  obtain ⟨d₂, h₂⟩ := exists_local_chart hF hC hsig h₁
  obtain ⟨κ, d, hκ, h, hlin⟩ := exists_linear hF hC (isLocalDisk_normalized hF hC h₂)
  exact ⟨κ, d, hκ, isRawDisk_of_local hF hC h hlin, rawCore_of_local hF hC hsig h hlin⟩

end QS.DefiniteDisk
