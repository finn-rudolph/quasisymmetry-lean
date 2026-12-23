module

public import QS.Proofs.FlatFrontierFixedEnds
import QS.Proofs.FlatFrontierObservations
import QS.Proofs.FlatFrontierSeqPair
import Mathlib.Tactic.Ring

/-! Exact transfer of the fixed row. Multiplying the source jet by μ⁴
keeps the row estimate independent of the slope. -/

public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows
open scoped Matrix

variable {d : FlatCollar} (hv : d.Valid)
    {ε₀ : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε₀ G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε₀ G k θ γ)
    {n : ℤ} (hn : n ≠ 0)
    {J : Set ℝ} {r ψ : ℝ} (hJ : d.IsSlopeComponent ε₀ k J r) (hψ : ψ ∈ J)

include hv hG hk hθ hn hJ hψ

theorem raw_eval (a : Fin 3 → ℝ) (i : Fin 3) :
    ‖(raw d θ γ a (param r n,ψ) *ᵥ
      (modeMu r n ^ 4 • d.obsV G r n (ψ,a 0))) i‖ =
    ‖(modeMu r n ^ 4 • fixedRow d θ γ (param r n) (ψ,a i)) ⬝ᵥ d.obsV G r n (ψ,a i)‖ := by
  let z := Complex.exp (Complex.I * n * (phaseDiff θ γ r (a i) (a 0) ψ : ℂ))
  have hz : ‖z‖ = 1 := FrontierSeq.norm_phase n _
  have he : z • d.obsV G r n (ψ,a i) = _ :=
    FlatFrontierObservations.transfer hv hG hk hθ hJ hn hψ (a i) (a 0)
  rw [Matrix.mulVec_smul,Pi.smul_apply]
  change ‖modeMu r n ^ 4 • ((fixedRow d θ γ (param r n) (ψ,a i) ᵥ*
    FrontierPair.shift θ γ (a i) (a 0) (param r n,ψ)) ⬝ᵥ d.obsV G r n (ψ,a 0))‖ =
    ‖(modeMu r n ^ 4 • fixedRow d θ γ (param r n) (ψ,a i)) ⬝ᵥ d.obsV G r n (ψ,a i)‖
  rw [FrontierPair.shift_eq _ _ _ hn,← Matrix.dotProduct_mulVec,← he,dotProduct_smul,
    smul_dotProduct,norm_smul,norm_smul,norm_smul,hz,one_mul]

theorem sigma_recover {a : Fin 3 → ℝ} {C K : ℝ} (ha : Recovers (raw d θ γ a (param r n,ψ)) C)
    (h : ∀ m : ℝ, ‖(modeMu r n ^ 4 • fixedRow d θ γ (param r n) (ψ,m)) ⬝ᵥ d.obsV G r n (ψ,m)‖ ≤ K) (m : ℝ) :
    ‖modeMu r n‖ ^ 4 * ‖d.sigmaMode G n (ψ,m)‖ ≤ C * K := by
  have H := ha (modeMu r n ^ 4 • d.obsV G r n (ψ,a 0)) K
    (fun i => (raw_eval hv hG hk hθ hn hJ hψ a i).le.trans (h _))
  rw [Pi.smul_apply,norm_smul,norm_pow] at H
  rw [FrontierSeq.same_amp hv hG hk hθ hJ hψ n m (a 0)]
  exact H

end QS.FlatFixed
