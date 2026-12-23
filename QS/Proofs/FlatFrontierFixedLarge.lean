module

public import QS.Proofs.FlatFrontierFixedRecover
public import QS.Proofs.FlatFrontierFixedPrincipal
import QS.Proofs.FlatFrontierSeqPair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The slope-weighted sigma estimate. When b²ψ ≤ 1 this follows from the datum. Otherwise the
three observations give b⁴ |σ| ≤ C b² (K + b |σ|), with K the datum divided by ψ. At small ψ
the last term can be absorbed, since b tends to infinity. -/

public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows

theorem absorb {C b K S : ℝ} (hb : 0 < b) (hS : 0 ≤ S) (hc : 2*C ≤ b)
    (h : b ^ 4 * S ≤ C * (b ^ 3 * (K / b + S))) : b ^ 2 * S ≤ 2*C*K := by
  have he : b^2 * S ≤ C * (K + b*S) := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hb)
    calc
      _ = b ^ 4 * S := by ring
      _ ≤ _ := h
      _ = _ := by field_simp
  have hs := mul_le_mul_of_nonneg_right hc (mul_nonneg hb.le hS)
  linarith

theorem eventually_steep {C : ℝ} (hC : 0 < C) :
    ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ r : ℝ, 1 ≤ slopeNorm r ^ 2 * ψ → C ≤ slopeNorm r := by
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr (sq_pos_of_pos hC))] with ψ hψ
  intro r h
  have hlt : C^2 * ψ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (sq_pos_of_pos hC)).mp hψ.2
  exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (slopeNorm_pos r).le
    (lt_of_mul_lt_mul_right (hlt.trans_le h) hψ.1.le))

variable {d : FlatCollar} (hv : d.Valid)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {n : ℤ} (hn : n ≠ 0) {P : Budget} {H : System ε d.L P d.active (fields d G n)}
    (S : Sharp H (normalC d) (normalF d) (FlatFixed.scale d * force d G))

include hv hG hk hθ hn S

theorem raw_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K r,
      Slopes.Large ⟨d,ε,k,P,d.sigmaMode G n⟩ ψ K r → ∀ m,
      ‖(modeMu r n ^ 4 • fixedRow d θ γ (param r n) (ψ,m)) ⬝ᵥ d.obsV G r n (ψ,m)‖ ≤
        B * (slopeNorm r ^ 3 * (K / slopeNorm r + ‖d.sigmaMode G n (ψ,0)‖)) := by
  have q := wave hv hG hk hθ H
  obtain ⟨B,hB,h⟩ := q.principal S rfl
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with ψ h
  intro K r hK m
  rw [fixedRow_dot d G θ γ hn r (ψ,m) (q.mm ψ K r hK m).self_of_nhds]
  exact h K r hK m

theorem weighted_sigma (hJ₁ : IsodynamicJoinGeometry) (hC : FlatFrontierEstimates)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, loss P ψ K →
      ∀ J r, d.IsSlopeComponent ε k J r → ψ ∈ J → ∀ m,
        slopeNorm r ^ 2 * ‖d.sigmaMode G n (ψ,m)‖ ≤ C * K := by
  obtain ⟨A,hA,hs⟩ := H.s.2
  obtain ⟨B,hB,hb⟩ := raw_bound hv hG hk hθ hn S
  obtain ⟨C,hC,hc⟩ := recovery hJ₁ hC hv hjet hG hk hθ n
  refine ⟨max A (2*(C*B)),hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hs,hb,hc,nonneg_of_est H.s.2.lose,
    eventually_steep (C := 2*(C*B)) (by positivity)] with ψ hs hb hc hu hx
  intro K hK J r hJ hz m
  have hk' := hu K hK
  rcases le_total (slopeNorm r ^ 2 * ψ) 1 with he|he
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hk')
    have ha := mul_le_mul_of_nonneg_left (hs (ψ*K) hK m) (sq_nonneg (slopeNorm r))
    apply ha.trans
    rw [show slopeNorm r ^ 2 * (A * (ψ*K)) = (slopeNorm r ^ 2 * ψ) * (A*K) by ring]
    exact mul_le_of_le_one_left (mul_nonneg hA.le hk') he
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hk')
    obtain ⟨a,ha⟩ := hc r he
    have hr := sigma_recover hv hG hk hθ hn hJ hz ha
      (hb K r ⟨hK,hk',he,J,hJ,hz⟩) 0
    rw [FrontierSeq.same_amp hv hG hk hθ hJ hz n m 0]
    apply absorb (slopeNorm_pos r) (norm_nonneg _) (hx r he)
    have ht : slopeNorm r ≤ ‖modeMu r n‖ := by
      rw [mu_norm]
      exact le_mul_of_one_le_right (slopeNorm_pos r).le (FrontierRows.one_le hn)
    rw [mul_assoc C B]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (slopeNorm_pos r).le ht 4)
      (norm_nonneg _)).trans hr

end QS.FlatFixed
