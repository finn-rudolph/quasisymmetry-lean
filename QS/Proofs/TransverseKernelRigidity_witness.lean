module

public import QS.Statements.TransverseKernelRigidity_witness
import QS.Proofs.RankOneDisk_witness
import QS.Proofs.TransverseKernelRigidityWitnessRows
import Mathlib.Tactic.NormNum

/-! Witnesses for `TransverseKernelRigidity`. The vertical disk supplies every post-solve row
through degree four. The moving arc is a separate test of the lower
equations, with strictly positive R₃₀. -/

namespace QS.TransverseKernelRigidityWitness

open FillingExample RankOne

private theorem rows {d : Disk} (h : d.HasRows) : d.data.TransverseRowsOn Set.univ := by
  intro l _
  exact ⟨h.rows 2 (by decide) (by decide) 0 (by decide) l,
    h.rows 3 (by decide) (by decide) 2 (by decide) l,
    h.rows 3 (by decide) (by decide) 0 (by decide) l,
    h.rows 4 (by decide) (by decide) 3 (by decide) l,
    h.rows 4 (by decide) (by decide) 2 (by decide) l,
    h.rows 4 (by decide) (by decide) 0 (by decide) l⟩

private theorem vertical_state {d : Data} (hb : d.c.b = 1) (hI : d.c.I = 1 / 2)
    (hframe : ∀ l : ℝ, d.k l = 1 ∧ d.τ l = 0 ∧ d.s l = 0) (l : ℝ) :
    d.G l = 1 / 4 := by
  have hk : d.k = fun _ => 1 := funext fun x => (hframe x).1
  norm_num [Data.G, Data.pD, Data.X, Data.T, Data.L₀, Data.K, hk,
    (hframe l).2.1, (hframe l).2.2, hb, hI]

public theorem vertical (p₀ : ℝ) : ∃ d, VerticalControl p₀ d ∧
    d.data.TransverseRowsOn Set.univ ∧ ∀ l : ℝ, d.data.G l = 1 / 4 := by
  obtain ⟨d, h⟩ := RankOneDiskWitness.vertical p₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hr, hI, _, hf⟩ := h.1
  exact ⟨d, h, rows hr, vertical_state h.2.1.2.1 hI hf⟩

end QS.TransverseKernelRigidityWitness

open QS.TransverseKernelRigidityWitness in
public theorem QS.TransverseKernelRigidity_witness.proof : QS.TransverseKernelRigidity_witness :=
  ⟨vertical, arc, inV, regular, riccati, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ _ _ => rfl, fun l =>
      ⟨rfl, rfl, rfl, zero_state l, k_moving l, row20 l, row32 l, row30 l⟩⟩
