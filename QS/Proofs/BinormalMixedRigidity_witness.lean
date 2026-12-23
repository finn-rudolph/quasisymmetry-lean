module

public import QS.Statements.BinormalMixedRigidity_witness
import QS.Proofs.BinormalMixedRigidityWitnessGeometry
import QS.Proofs.BinormalMixedRigidityWitnessJets
import QS.Proofs.RankOneDiskWitnessAssembly

/-! The quartic equality case of `BinormalMixedRigidity`. Reconstruct the actual rows from the
unit disk, using the midplane section and longitude shift of `RankOneDisk`. -/

namespace QS.BinormalMixedRigidityWitness

open RankOneDiskWitness FillingExample BoozerDisk

private theorem rows {d : RankOne.Disk} (h : d.HasRows) : d.data.MixedRowsOn Set.univ := by
  have h2 := h.rows 2 (by decide) (by decide)
  have h3 := h.rows 3 (by decide) (by decide)
  have h4 := h.rows 4 (by decide) (by decide)
  exact ⟨fun l _ => ⟨h2 0 (by decide) l,h2 1 (by decide) l,h3 0 (by decide) l,
    h3 1 (by decide) l,h3 2 (by decide) l⟩,
    fun l _ => ⟨h4 2 (by decide) l,h4 3 (by decide) l⟩⟩

private theorem mixed (p₀ : ℝ) : ∃ d, UnitControl mixedPrimitive id p₀ d ∧
    d.data.c.InL ∧ d.data.c.e = -2 ∧ d.data.c.higher 0 4 = 1/2 ∧
    d.data.MixedRowsOn Set.univ := by
  obtain ⟨d,hu,hg,hx,he,h4⟩ := unit_control good d0 (filling p₀) signature
    (fun H => 2 * jet H 2 0 = 1 ∧ 2 * jet H 1 2 = -2 ∧ jet H 0 4 = 1/2)
    (fun _ h => gauge h)
  rw [BinormalMixedRigidityWitness.psi] at hu
  refine ⟨d,hu,hg.2.resolve_left ?_,he,h4,?_⟩
  · intro hv
    exact zero_ne_one (hv.1.symm.trans hx)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hr,_⟩ := hu
    exact rows hr

end QS.BinormalMixedRigidityWitness

public theorem QS.BinormalMixedRigidity_witness.proof : QS.BinormalMixedRigidity_witness :=
  QS.BinormalMixedRigidityWitness.mixed
