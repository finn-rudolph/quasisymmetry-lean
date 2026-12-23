module

public import QS.Lib.IndependentClockExclusionJetRows
import QS.Lib.ActiveClockFieldActivity
import QS.Lib.ActiveClockFieldInfinity

/-! When the first pair is absent the weight ≥ 2 part of the
oscillatory contribution to M has only one term. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula Parameter ActiveClock Pressure Cert

noncomputable section

def mid (m : ℕ) := decide (2 ≤ deg point.w m)
def eraseFirst (i : ℕ) := if i = 19 ∨ i = 20 then zeroF else Formula.x i

theorem mid_m : check eraseFirst 39 (splitBy mid (modeRow tailM))
    (prod [.c 24,x 3,x 4,x 5,x 22]) = true := by decide +kernel

theorem rest_m : good point.w point.w 1 1 (rest mid (modeRow tailM)) = true := by
  decide +kernel

theorem mid_val {u : Site} (ha : ¬u.present 1 1) :
    eval u.jets (splitBy mid (modeRow tailM)) = 24*(u.n⁻¹*(u.x*(u.p*u.b 2 2))) := by
  obtain ⟨he,hf⟩ := inactive_zero u.data.regular u.data.center (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) ha
  have hh : (fun i => (eraseFirst i).val u.jets) = u.jets := by
    funext i
    unfold eraseFirst
    split
    next hi =>
      have hv : zeroF.val u.jets = 0 := by simp [zeroF,Formula.val]
      rw [hv]
      rcases hi with rfl|rfl
      · exact he.symm
      exact hf.symm
    rfl
  have hv := formula mid_m u.jets
  rw [hh] at hv
  have hn : u.jets 3 = u.n⁻¹ := jet_n_inv _ _
  simp only [prod,Formula.val,hn,Int.cast_ofNat] at hv
  exact hv

end
end QS.ClockExclusion.Edge
