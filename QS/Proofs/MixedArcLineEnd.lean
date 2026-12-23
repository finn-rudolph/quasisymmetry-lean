module

public import QS.Proofs.MixedArcNarrow
public import QS.Proofs.MixedArcWide
public import QS.Proofs.MixedArcLineUnitEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exhaust the three orders of B. Transfer to the chart with x a unit in the middle case. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y B R U : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d r : ℚ}

open QS.MomentField.Puiseux


theorem Line.impossible (s : Line D I c w iw m f x y F B R) : False := by
  obtain ⟨v,z⟩ := s.at_pole
  rcases v.cases_bound B 0 with h|⟨q,hb,hq⟩
  · rcases h.cases with hs|he
    · exact (show Narrow v I c w iw m f x y F B R from ⟨z,hs⟩).impossible
    obtain ⟨u,t,hb⟩ := z.move he
    exact (show LineUnit u I c w iw m f x y F B R from ⟨t,hb⟩).impossible
  exact (show Wide v I c w iw m f x y F B R (-q) from
    ⟨z,by linarith,by simpa using hb⟩).impossible

end
end QS.RankMixed.MixedArc
