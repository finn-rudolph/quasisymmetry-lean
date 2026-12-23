module

public import QS.Proofs.FlatFrontierFull
import QS.Proofs.FlatFrontierPrimitive

/-! Full constraints with the slow column retained, up to row five.
The strong estimate on sources is needed only for the forcing. -/

public section

namespace QS.FrontierOrbit

open Set FlatCollar FrontierStrip FrontierSeq FrontierRows

theorem exists_full (hC : FlatFrontierEstimates) (hJ2 : IsodynamicJoinShear)
    {d : FlatCollar} (hv : d.Valid) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    (hσ : Gain d (d.sigmaMode G)) (hh : Gain d (d.sourceMode G)) :
    ∃ W s M, Smooth W ε d.L ∧ Block d ε s W.top W.H M ∧ Forcing W d G := by
  obtain ⟨R,_,s,u,h,hl,hc,-,-,-,hf⟩ := primitive_rows hC hJ2 hv hj hG hk hθ
  obtain ⟨N,a,ha,hf'⟩ := hf hσ hh
  exact ⟨R.bundle d,s,R.normalized d,h.bundle hv,Kernel.block h hl hv,forcing hv hG h hc ha hf'⟩

end QS.FrontierOrbit
