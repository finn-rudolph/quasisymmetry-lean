module

public import QS.Statements.AnalyticRigidity_witness
import QS.Proofs.AnalyticIntervalRigidity_witness
import QS.Proofs.AnalyticIntervalReduction

/-! # The witness of the theorem on accumulating surfaces

The varying-pressure filling satisfies the hypotheses of the interval
theorem, and the label `1/8` of its interval is an accumulation point of
quasisymmetric labels. -/

namespace QS

open FillingExample

public theorem AnalyticRigidity_witness.proof : AnalyticRigidity_witness := by
  intro p₀
  obtain ⟨hN, hB, hs, hI, hQ, hp⟩ := AnalyticIntervalRigidity_witness.proof p₀
  have ht : (1 / 8 : ℝ) ∈ I := by constructor <;> norm_num
  exact ⟨hN, hB, hs, ⟨1 / 8, hI.1 ht, accPt_quasisymmetricLabels hI.1 (hI.2.1.mem_nhds ht) hQ⟩, hp⟩

end QS
