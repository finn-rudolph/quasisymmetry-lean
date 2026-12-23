module

public import QS.Proofs.ZeroJoinHighSecond

/-! Finite jets of the four tests in the differential reduction. -/

public section

namespace QS.Meridian.High.Join

/-- Strength variation on the joining leaf is read only by the slow test. -/
theorem tests {b : Join 0} {x : E3} (hx : x ∈ b.S) (hl : HasAngularLeaves b.V b.B b.s b.I) :
    Tests b.f x :=
  ⟨J_visible hx,delta_visible hx,quad_visible hx,obs_visible hx hl⟩

end QS.Meridian.High.Join
