module

public import QS.Proofs.FlatFrontierPairLimit
import QS.Proofs.FlatFrontierComponents

/-! The uniform small-power estimate for σ follows by the sequential
criterion. The two testing meridians can be chosen after taking a limit. -/

public section

namespace QS.FrontierSeq

open Set Filter Topology FlatCollar FrontierRows FlatFrontierComponents FrontierShell FrontierStrip

variable {W : Model} {d : FlatCollar} {ε₀ ε : ℝ} {G : E3 → E3}
  {k : ℤ × ℤ} {θ γ : Plane → ℝ}

theorem sigma_gain (hJ1 : IsodynamicJoinGeometry) (hJ2 : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) (hv : d.Valid) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (hG : d.IsLevelMap ε₀ G) (hk : d.IsComplement k) (hθ : d.IsAngleLift ε₀ G k θ γ)
    (hw : FrontierRows.Valid W d ε₀ ε G k θ γ)
    (hl : W.lead = principal d θ γ) (hpiv : Pivot W d) :
    Improves d (d.sigmaMode G) (fun _ _ => True) := by
  obtain ⟨hF,-,-,-,hb,-,hc,-⟩ := hC d hv hj
  have hσ : d.ModeBound 1 {d.sigmaMode G} := read_modes hv hG hc hv.sigma_smooth hb
  refine improves_of_test hv hF (mode_zero hσ _) ?_
  intro q _ hbig
  obtain ⟨v⟩ := Sample.selected hJ2 hv hj hG hk hc hv.sigma_smooth hb (Or.inl rfl) hbig
  obtain ⟨p,hp,φ,hφ,ht⟩ := v.limit
  have hq := hbig.sub φ hφ
  have hn := (q.sub φ hφ).freq_slow hσ hq
  have hr := (v.sub φ hφ).slope_slow hq (weighted_sigma hC hJ2 d hv hj k hk hG 1)
  obtain ⟨m₀,m,ht₀,hm,hg,hne⟩ := separation hv hG hk hθ hC hj hJ1 hp
  exact (v.sub φ hφ).pair_contra hG hθ hn hr hv hk hw (hpiv _ ht₀) (hpiv _ hm) hp ht
    (FrontierPair.visible hv hG hk hθ hC hJ2 hj hl hp hg hne) hσ hq

end QS.FrontierSeq
