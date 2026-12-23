module

public import QS.Proofs.TransverseInvConditions
public import QS.Proofs.TransverseInvOrbit
public import QS.Proofs.TransverseInvOrder

/-! The local end tests and the algebraicity argument share the moving state. Only the latter
supplies places at arbitrary ends. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable [CharZero LField]

structure Path (z : Jet LField) : Prop extends Correct z where
  origin : ∃ w : Jet ℝ⟦X⟧, Germ w ∧ z = complexJet w
  changeK : z.D z.K ≠ 0
  closed : IsDerivOn z.orbit z.D

end

end QS.RankTransverse.V
