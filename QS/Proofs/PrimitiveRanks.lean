module

public import QS.Statements.PrimitiveRanks
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.PrimitiveRankSignature
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankReturn

/-! Assembly of the five clauses of `PrimitiveRanks`. -/

open QS.PrimitiveRank in
public theorem QS.PrimitiveRanks.proof : QS.PrimitiveRanks := by
  intro U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ hC
  obtain ⟨d, σ, hS⟩ := exists_signature U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ hC
  refine ⟨hamiltonianProjection U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ hC,
    coreEstimates U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ hC, d, σ, hS, ?_, ?_⟩
  · rintro rfl
    exact zeroRankData U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ hC σ hS
  · intro hd
    exact signedLabel U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ hC d σ hS hd
