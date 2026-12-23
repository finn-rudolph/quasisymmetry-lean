module

public import QS.Statements.RankOneDisk_witness
import QS.Proofs.CoreExampleControlsGeo
import QS.Proofs.RankOneDiskWitnessFree
import QS.Proofs.RankOneDiskWitnessAssembly
import QS.Proofs.RankOneDiskWitnessGauges

/-! The two unit examples of `PrimitiveRanks` with the disks and rows of `RankOneDisk`. The examples
are used by the witnesses for `TransverseKernelRigidity`, `BinormalSliceRigidity` and
`RankOneCircle`. -/

namespace QS.RankOneDiskWitness

open CoreExample FillingExample
open BoozerDisk (jet)

/-- Unit V control, with the midplane quartic of coefficient sixteen. -/
public theorem vertical (p₀ : ℝ) : ∃ d, VerticalControl p₀ d := by
  obtain ⟨d,hu,hg,hx,h4⟩ := unit_control (n := fun _ => north) (p₀ := p₀)
    vertAxi_good (by norm_num [vertAxi])
    (by rw [vertAxi_psi]; exact hasRankOneFilling_vertical p₀)
    (by rw [vertAxi_psi]; exact hasPrimitiveSignature_vertical)
    (fun H => 2 * jet H 2 0 = 0 ∧ jet H 4 0 = 16) (fun _ h => h.vertical)
  rw [vertAxi_psi] at hu
  refine ⟨d, hu, hg.2.resolve_right ?_, h4⟩
  intro hl
  exact zero_ne_one (hx.symm.trans hl.1)

/-- Unit L control, with vanishing mixed cubic and vertical quartic of coefficient one. -/
public theorem radial (p₀ : ℝ) : ∃ d, RadialControl p₀ d := by
  obtain ⟨d,hu,hg,hx,he,h4⟩ := unit_control (n := id) (p₀ := p₀)
    radAxi_good (by norm_num [radAxi])
    (by rw [radAxi_psi]; exact hasRankOneFilling_radial p₀)
    (by rw [radAxi_psi]; exact hasPrimitiveSignature_radial)
    (fun H => 2 * jet H 2 0 = 1 ∧ 2 * jet H 1 2 = 0 ∧ jet H 0 4 = 1)
    (fun _ h _ => h.radial)
  rw [radAxi_psi] at hu
  refine ⟨d, hu, hg.2.resolve_left ?_, he, h4⟩
  intro hv
  exact zero_ne_one (hv.1.symm.trans hx)

end QS.RankOneDiskWitness

open QS.RankOneDiskWitness in
public theorem QS.RankOneDisk_witness.proof : QS.RankOneDisk_witness :=
  ⟨fun p₀ => ⟨vertical p₀, radial p₀⟩, free⟩
