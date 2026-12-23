module

public import QS.Statements.BinormalSliceRigidity_witness
import QS.Proofs.BinormalSliceRigidityWitnessRadial
import QS.Proofs.BinormalSliceRigidityWitnessLocal
import Mathlib.Tactic.NormNum

/-! Witnesses for `BinormalSliceRigidity`. The radial equilibrium is an actual periodic
disk. The independently constructed travelling wave tests the five local
equations through degree three on an open interval around zero. -/

open QS.BinormalSliceRigidityWitness in
public theorem QS.BinormalSliceRigidity_witness.proof : QS.BinormalSliceRigidity_witness := by
  constructor
  · intro p₀
    obtain ⟨d, h, low, _, _, hm⟩ := radial p₀
    refine ⟨d, h, low, fun l => ⟨(hm l).1, ?_⟩⟩
    rw [(hm l).2]
    norm_num
  · obtain ⟨d, J, hc, w, hs, reg, ric, low⟩ := local_wave
    refine ⟨d, J, w.zero, w.conn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, w.k0, w.x0, hs, reg, ric, low,
      w.laws⟩
    all_goals rw [hc]
    · exact profile_inL
    all_goals simp [profile]
