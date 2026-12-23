module

public import QS.Proofs.FlatFrontierTrackBundle
public import QS.Proofs.FlatFrontierKernelPivot
import QS.Proofs.FlatFrontierDriveReduced
import QS.Proofs.FlatFrontierDriveFull
import QS.Proofs.FlatFrontierLeading
import QS.Proofs.FlatFrontierPhysical

/-! Inputs before iterating either constraint. -/

public section

namespace QS.FrontierRows

open Set FlatCollar FrontierStrip FrontierSeq

theorem primitive_rows (hC : FlatFrontierEstimates) (hJ2 : IsodynamicJoinShear)
    {d : FlatCollar} (hv : d.Valid) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ) :
    ∃ R I s u, Regular R d ε ∧ Leading R d ε s u ∧ Cancellation R ε ∧ Bounded I d ε ∧
      I.Transports d ε G k θ γ ∧ ReducedBase I R d ε G k θ γ ∧
      (Gain d (d.sigmaMode G) → Gain d (d.sourceMode G) → ∃ N a, 1 < a ∧ FullBase R d G N a) := by
  let w : Strip d ε := ⟨hv,hG.width,hG.le_width⟩
  have c := w.H_zero hG (hj 0)
  have hd := w.driving hG hC hj
  exact ⟨w.system,w.input hG θ γ,w.firstD,w.firstU,w.regular c,w.leading c,
    w.cancellation,w.bounded hG hk hθ,transport_V hv hG hk hθ rfl,
    w.drive_reduced hG hk hθ hd hC hj hJ2,w.drive_full hG hd hC hj⟩

end QS.FrontierRows
