module

public import QS.Proofs.FlatFrontierFixedLarge
public import QS.Proofs.FlatFrontierFixedAngular

/-! The conclusion on the base meridian. On a slope component use the weighted phase estimate. Off
the active set sigma vanishes on the entire meridian, so its angular derivatives vanish there
too. -/

public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows

theorem zero_dm {f : Field} {ψ : ℝ} (h : ∀ m, f (ψ,m) = 0) : ∀ m, dm f (ψ,m) = 0 := by
  intro m
  change deriv (fun z => f (ψ,z)) m = 0
  rw [funext h,deriv_const]

variable (hJ₁ : IsodynamicJoinGeometry) (hJ₂ : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) {d : FlatCollar} (hv : d.Valid)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    {ε₀ : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε₀ G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε₀ G k θ γ)
    {n : ℤ} (hn : n ≠ 0) {P : Budget} {H : System ε₀ d.L P d.active (fields d G n)}
    (S : Sharp H (normalC d) (normalF d) (FlatFixed.scale d * force d G))

include hJ₁ hJ₂ hC hv hjet hG hk hθ hn S

theorem estimate_derivatives :
    Est (loss P) (dm (d.sigmaMode G n)) ∧ Est (loss P) (dm (dm (d.sigmaMode G n))) := by
  obtain ⟨C,hC,h⟩ := weighted_sigma hv hG hk hθ hn S hJ₁ hC hjet
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  obtain ⟨B,hB,hb⟩ := phase_cost hG.width hv.length ht hg n
  have he : ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, loss P ψ K → ∀ m,
      ‖dm (d.sigmaMode G n) (ψ,m)‖ ≤ B*C*K ∧
        ‖dm (dm (d.sigmaMode G n)) (ψ,m)‖ ≤ B*C*K := by
    filter_upwards [h,active_cover hv hJ₂ hjet hk hG.width,
      nonneg_of_est H.s.2.lose,Ioc_mem_nhdsGT hG.width] with ψ he ha hk' hψ
    intro K hK m
    by_cases h : ψ ∈ d.active
    · obtain ⟨J,r,hJ,hx⟩ := ha h
      obtain ⟨h₁,h₂⟩ := sigma_derivatives hv hG hk hθ hJ hx n m
      obtain ⟨hn₁,hn₂⟩ := hb r ψ (hJ.mem_strip hx) m
      have hw := he K hK J r hJ hx m
      have h' (z : ℂ) (hz : ‖z‖ ≤ B*slopeNorm r ^ 2) :
          ‖z*d.sigmaMode G n (ψ,m)‖ ≤ B*C*K := by
        rw [norm_mul,mul_assoc]
        apply (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hw hB.le
      rw [h₂,h₁]
      exact ⟨h' _ hn₁,h' _ hn₂⟩
    · have h₀ := zero_dm (sigma_zero hv hG hψ h n)
      rw [zero_dm h₀ m,h₀ m,norm_zero]
      exact ⟨mul_nonneg (mul_pos hB hC).le (hk' K hK),mul_nonneg (mul_pos hB hC).le (hk' K hK)⟩
  exact ⟨⟨B*C,mul_pos hB hC,he.mono fun _ h _ hK m => (h _ hK m).1⟩,
    ⟨B*C,mul_pos hB hC,he.mono fun _ h _ hK m => (h _ hK m).2⟩⟩

theorem level_estimates :
    let w := fields d G n
    Est (loss P) w.u ∧ Est (loss P) (chartX w.y) ∧ Est (loss P) (chartX w.d) ∧
      Est (loss P) (chartX w.e) ∧ Est (loss P) (chartX w.p) ∧ Est (loss P) (chartX w.s) := by
  obtain ⟨h₁,h₂⟩ := estimate_derivatives hJ₁ hJ₂ hC hv hjet hG hk hθ hn S
  obtain ⟨he,hp⟩ := H.finish h₁ h₂
  exact ⟨H.v.2,H.xy.1.2,H.xd'.2,he,hp,H.xs.2⟩

end QS.FlatFixed
