module

public import QS.Statements.DefiniteBoozerDisk
import QS.Proofs.DefiniteDiskCover
import QS.Proofs.DefiniteDiskLeaves
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Proof of `DefiniteBoozerDisk` (`statements/DefiniteBoozerDisk.md`).

`DefiniteDisk.exists_raw_disk` gives a Boozer disk of the given equilibrium in its own units,
with strength gradient `κ du` at the center, `κ > 0`, and the complete small leaves. It is
proved from the local construction `DefiniteDisk.exists_local_disk` (DefiniteDiskConstruction;
the clauses that do not follow from the others, DefiniteDiskLocal) by a rotation making
`db(0) = κ du` (DefiniteDiskRotate) and by shrinking the flux interval (DefiniteDiskLeaves).
With `m = b(0)`, the field unit `b₀ = m`, the length unit `d = κ/√m` and the flux factor
`r = κ/m` (so `m = d²/r²` and `κ = r m`), `scaled` is the normalized disk;
`isBoozerDisk_scaled` and `coversCore_scaled` check every clause. -/

open QS.DefiniteDisk

public theorem QS.DefiniteBoozerDisk.proof : QS.DefiniteBoozerDisk := by
  intro U Γ B p s I hfill Φ K Ψ A a F₀ A₀ Ψ₀ ε hcore hsig
  obtain ⟨κ, d, hκ, hraw, hcov⟩ :=
    exists_raw_disk U Γ B p s I hfill Φ K Ψ A a F₀ A₀ Ψ₀ ε hcore hsig
  have hm : 0 < d.b 0 := b_zero_pos hraw
  have hsq : 0 < Real.sqrt (d.b 0) := Real.sqrt_pos.2 hm
  have he : 0 < κ / Real.sqrt (d.b 0) := div_pos hκ hsq
  have hr : 0 < κ / d.b 0 := div_pos hκ hm
  have hrel : d.b 0 = (κ / Real.sqrt (d.b 0)) ^ 2 / (κ / d.b 0) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hm.le]
    field_simp
  have hκ' : κ = κ / d.b 0 * d.b 0 := by field_simp
  exact ⟨⟨d.b 0, κ / Real.sqrt (d.b 0)⟩, scaled d (d.b 0) (κ / Real.sqrt (d.b 0)) (κ / d.b 0),
    isBoozerDisk_scaled hfill.equilibrium hraw hm rfl he hr hrel hκ',
    coversCore_scaled hraw hcov hcore hm rfl he hr hrel⟩
