module

public import QS.Proofs.FlatFrontierPrincipal
import QS.Proofs.FlatFrontierPrimitive

/-! Input to the high-mode elimination and fixed-mode tests. -/

public section

namespace QS.FrontierRows

open Set FlatCollar FrontierStrip

/-- The equations in the chart, after six iterations of meridional transport on the reduced
constraint. The pivot assertion is conditional since it alone needs the geometry theorem
`IsodynamicJoinGeometry`. -/
theorem exists_model (hC : FlatFrontierEstimates) (hJ2 : IsodynamicJoinShear)
    {d : FlatCollar} (hv : d.Valid) (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    {ε₀ : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε₀ G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε₀ G k θ γ) :
    ∃ ε W, Valid W d ε₀ ε G k θ γ ∧ W.lead = principal d θ γ ∧
      (IsodynamicJoinGeometry → Pivot W d) := by
  obtain ⟨R,I,s,u,h,hl,hc,hi,ht,hr,-⟩ := primitive_rows hC hJ2 hv hjet hG hk hθ
  refine ⟨ε₀,I.model R d θ γ,valid hv hG hk hθ h hi hc ht hr,rfl,fun hJ1 => ?_⟩
  obtain ⟨c⟩ := FlatFixed.shell_exists hv hJ1 hC hjet hG
  exact Kernel.pivot h hl hv c (fun _ _ => rfl)

end QS.FrontierRows
