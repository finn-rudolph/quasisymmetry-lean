module

public import QS.Statements.IsodynamicNonzeroPairingJoin
import QS.Proofs.IsodynamicJoinInputs
import QS.Proofs.IsodynamicJoinFixedModes
import QS.Proofs.IsodynamicJoinTests
import QS.Proofs.IsodynamicJoinGlue
import QS.Proofs.IsodynamicJoinOrder
import QS.Proofs.ZeroJoinLocal

/-! `IsodynamicJoinInputs` supplies the reference. The exact order gives the four tests by
`IsodynamicJoinTests`. The estimate at loss 1/4 is `IsodynamicJoinFixedModes`. -/

namespace QS
open Set Metric

namespace IsoJoin

variable {d : IsoJoin}

/-- **Local vanishing at a nonzero-pairing join of finite order.** `K = R` on an open set
containing the joining leaf. -/
theorem local_rotation (ok : d.Valid) (hA : d.A d.t₀ ≠ 0) {X : ℝ → ℝ × ℝ → E3} {M N : ℤ}
    (tr : IsFamilyTranslation d.V d.B d.s d.I X M N d.Φ d.K)
    (ord : ∃ n, ¬ HasFluxStrengthJet d.B X d.t₀ n) :
    ∃ W : Set E3, IsOpen W ∧ d.S ⊆ W ∧ ∀ x ∈ W, d.K x = rotationField d.o d.e x := by
  have core := ok.toCore
  have speed := JoinInputs.speed_ne_zero ok
  have h := core.setting speed
  obtain ⟨c, hc⟩ := h.center
  -- One profile and neighbourhood for all small radii and both sides
  obtain ⟨α, U, hα, ha, r₁, hr₁, hin⟩ := IsodynamicJoinInputs.proof d ok c hc
  -- The orbit, the nonzero pairing and the reference jets
  have orb : d.Orbit := ⟨X d.t₀, M, N, tr.family.chart _ core.mem, tr.orbit _ core.mem⟩
  have hαc : α c ≠ 0 := by rwa [hα]
  have jets : d.Jets α := (hin r₁ ⟨hr₁, le_rfl⟩ 1 (Or.inl rfl)).jets
  -- The first nonzero order supplies the four tests.
  obtain ⟨j, hj⟩ := exactOrder_of_family ok tr.family ord ha jets
  have vis : ∀ x ∈ d.S, d.Tests α x :=
    IsodynamicJoinTests.proof d core orb speed c hc α U hαc ha jets j hj
  obtain ⟨r₂, hr₂, H1⟩ := IsodynamicJoinFixedModes.proof d ok hA c hc α U ha
  have left : ∀ r ∈ Ioc 0 (min r₁ r₂), r ∈ Ioc 0 r₁ :=
    fun _ hr => ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  apply h.local_rotation hc (adapted_ref core ha) (lt_min hr₁ hr₂)
    (fun r hr τ hτ => inputs_ref core ha (hin r (left r hr) τ hτ))
    (fun x hx => (tests_iff x).mp (vis x hx))
  intro r hr τ hτ n hn
  have hr2 : r ∈ Ioc 0 r₂ := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  exact fixed_modes core ha (hin r (left r hr) τ hτ) ((H1 r hr2).2 τ hτ n hn)

end IsoJoin
end QS

public theorem QS.IsodynamicNonzeroPairingJoin.proof : QS.IsodynamicNonzeroPairingJoin := by
  intro d ok hA X M N tr ord D hD hmem
  obtain ⟨W, hWo, hSW, hW⟩ := QS.IsoJoin.local_rotation ok hA tr ord
  exact QS.collar_of_open ok.band hD hmem hWo hSW hW
