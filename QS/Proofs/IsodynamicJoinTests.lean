module

public import QS.Statements.IsodynamicJoinTests
import QS.Proofs.IsoTestFast
import QS.Proofs.IsoTestSlow
import QS.Proofs.IsodynamicJoinGlue

/-! The four tests of `IsodynamicJoinTests`. The order hypothesis at index zero gives constant Λ.
The slow test uses the full exact order. All tests are in the common jet domain. -/

open QS Meridian.High

private theorem tests_of_order {A₀ : ℝ} {b : Join A₀} {j : ℕ} (o : b.Order j)
    {x : E3} (hx : x ∈ b.S) : Tests b.f x :=
  ⟨Join.J_visible hx, Join.delta_visible_of_constant o.iso hx,
    Join.quad_visible_of_constant o.iso hx, Join.obs_visible_of_order o hx⟩

public theorem QS.IsodynamicJoinTests.proof : QS.IsodynamicJoinTests := by
  intro d core orb speed c hc α U _ ha jets j hj x hx
  let b := core.join orb speed hc ha jets rfl
  have o : b.Order j := ⟨hj.1, hj.2.1, hj.2.2⟩
  have hb : x ∈ b.S := hx
  exact (IsoJoin.tests_iff (d := d) (α := α) x).mpr (tests_of_order o hb)
