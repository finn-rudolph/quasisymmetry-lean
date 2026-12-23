module

public import QS.Statements.IndependentClockExclusion
import QS.Proofs.IndependentClockDimension
import QS.Proofs.IndependentClockExclusionGrowing
import QS.Proofs.IndependentClockExclusionProjection
import QS.Lib.IndependentClockExclusionFastEnd

/-! Invoke `IndependentClockDimension` at exactly the given Taylor center.
Select a place of its finite field and exclude the three possible
orders of tilt motion and speed. -/

namespace QS.ClockExclusion

open Pressure

theorem Site.impossible (u : Site) : False := by
  rcases u.cases with ⟨_,h⟩ | ⟨_,h⟩ | h
  · exact h.impossible
  · exact h.impossible
  exact h.impossible

end QS.ClockExclusion

open QS QS.Pressure QS.ClockExclusion in
public theorem QS.IndependentClockExclusion.proof : QS.IndependentClockExclusion := by
  intro d J hr hc s hs h hn ha
  obtain ⟨_,clocks,dim⟩ := IndependentClockDimension.proof d J hr hc s hs h ha
  have hk : IsAlgebraic (d.pairClockField s) (taylorAt d.k s) := by
    by_contra ht
    have hd : Data d J s := ⟨IndependentClock.chart hr hc hs h ha ht,hn⟩
    have hf : Fields d s := (dim ht).2.imp And.right And.right
    obtain ⟨u⟩ := site hd hf
    exact u.impossible
  refine ⟨hk,?_⟩
  by_contra ht
  exact clocks.mp ht hk
