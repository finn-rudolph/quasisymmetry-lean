module

public import QS.Lib.ClockZeroPlaceRead
public import QS.Lib.ParticularPlaceCZeroValue

/-! Apply a checked face to a vanishing raw row. -/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code

open PressurePlace PressurePlace.Face Formula RowLift Cert

noncomputable section

theorem direct_ok {W : ℕ → Vec} {rs : List Vec} {a : Vec} {p : CPoly} {f : Formula}
    {l : Scales} {v : Place} {z : ℕ → Ser} {y : ℕ → ℂ} {r s t d u b : ℂ}
    (h : direct W rs a p f = true) (hz : eval z p = 0)
    (hi : Inside l v rs) (hl : Slots l v W z (vals y r s t d u b)) (hn : y 2*y 3 = 1) :
    f.val (params y Complex.I r s t d u b) = 0 := by
  obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp h
  exact raw_ok hr hn (hl.vanish hi hb hz)

end

end QS.ClockCurve.Curve.ZeroPlace.Code
