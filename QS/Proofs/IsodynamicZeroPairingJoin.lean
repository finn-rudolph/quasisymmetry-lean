module

public import QS.Statements.IsodynamicZeroPairingJoin
import QS.Statements.IsodynamicJoinInputs
import QS.Proofs.IsodynamicJoinInputs
import QS.Proofs.IsodynamicJoinGlue
import QS.Proofs.IsodynamicZeroJoinSlow
import QS.Proofs.ZeroJoinHighGeometry
import QS.Proofs.IsodynamicCentralOrbit
import QS.Proofs.ZeroJoinLocal

/-! The slow test uses constant strength. The other three tests, the fixed modes and the collar
argument are those of `ZeroPairingJoin`. -/

open QS Meridian.High in
public theorem QS.IsodynamicZeroPairingJoin.proof : QS.IsodynamicZeroPairingJoin := by
  intro d ok hA D hD ht₀
  have core := ok.toCore
  have speed := JoinInputs.speed_ne_zero ok
  have h := core.setting speed
  obtain ⟨c, hc⟩ := h.center
  obtain ⟨α,U,hα,ha,r₀,hr₀,hin⟩ := IsodynamicJoinInputs.proof d ok c hc
  have jets := (hin r₀ ⟨hr₀, le_rfl⟩ 1 (Or.inl rfl)).jets
  let b := core.join (IsoZeroJoin.central_orbit ok) speed hc ha jets (hα.trans hA)
  have vis : ∀ x ∈ b.S, Tests b.f x := fun _ hx =>
    ⟨Join.J_visible hx, Join.delta_visible hx, Join.quad_visible hx,
      Join.obs_visible_iso ok.leaves.constant hx⟩
  have inputs := fun r hr τ hτ => IsoJoin.inputs_ref core ha (hin r hr τ hτ)
  obtain ⟨W,hWo,hSW,hW⟩ := h.local_rotation hc (IsoJoin.adapted_ref core ha) hr₀ inputs vis
    (fun r hr τ hτ => h.fixed_mode (IsoJoin.adapted_ref core ha) (hα.trans hA) (inputs r hr τ hτ) hr.1 hτ)
  exact collar_of_open ok.band hD ht₀ hWo hSW hW
