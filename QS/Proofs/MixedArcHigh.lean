module

public import QS.Proofs.MixedArcBranch0
public import QS.Proofs.MixedArcBranch1
public import QS.Proofs.MixedArcBranch2
public import QS.Proofs.MixedArcToPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The leading equation leaves three branches. Each has a nonzero obstruction at a finite order. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Angular

variable {p : Germ K} {r θ : ℚ} {L l N g i a t Y u b : K} {c : Profile}

theorem Point.impossible (h : Point p θ c L l N g i a t Y u b) : False := by
  rcases h.leading.roots with ⟨hu,hb⟩|⟨hu,hb⟩|⟨hu,hb⟩
  · apply Point.Branch0.impossible h
    · simpa only [Point.Branch0.U0,sub_zero] using hu
    · simpa only [Point.Branch0.B0,sub_zero] using hb
  · apply Point.Branch1.impossible h
    · convert hu using 1
      unfold Point.Branch1.U0
      ring
    · simpa only [Point.Branch1.B0,sub_zero] using hb
  · apply Point.Branch2.impossible h
    · convert hu using 1
      unfold Point.Branch2.U0
      ring
    · convert hb using 1
      unfold Point.Branch2.B0
      ring

end Angular

theorem HighProjection.impossible {v : Place K} {I L N w iw m f x y : K}
    {c : Profile} {d : ℚ} (h : HighProjection v I L N c w iw m f x y d) : False := by
  obtain ⟨g,i,a,t,Y,u,b,hp⟩ := h.to_point
  exact hp.impossible

end
end QS.RankMixed.MixedArc
