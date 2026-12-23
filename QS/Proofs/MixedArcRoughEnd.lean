module

public import QS.Proofs.MixedArcRough
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Induction on jet depth, using the undivided dynamics. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

variable {s : Rise K} {b r : ℚ}

namespace Rough

variable (p : Rough s I c w iw m f x y F b) {n : ℕ}
include p


theorem depth (k : ℕ) : RoughDepth s c w iw m x y b k := by
  have hb := p.hb
  have hr := p.hr
  induction k with
  | zero =>
    exact ⟨p.z.s.hw.bound,p.z.s.hiw.bound.mono (by norm_num),
      p.z.s.hm.bound.mono (by linarith),p.hx,p.z.hy.bound,p.hu,p.ha⟩
  | succ k a =>
    refine ⟨⟨a.W.bd,?_⟩,⟨a.V.bd,?_⟩,⟨a.M.bd,?_⟩,⟨a.X.bd,?_⟩,
      ⟨a.Y.bd,p.dy a⟩,⟨a.B.bd,p.dt a⟩,⟨a.A.bd,p.da a⟩⟩
    · rw [p.z.s.sys.arc.dw]
      exact (((s.num 2 k).mul a.W).mul a.X).up (by linarith)
    · rw [p.z.di]
      exact (((s.num 2 k).neg.mul a.X).mul a.V).up (by linarith)
    · rw [p.z.s.sys.arc.dm]
      exact ((s.one k).up (by linarith)).add
        ((((s.num 2 k).mul a.Y).mul a.V).up (by linarith))
    · exact a.B.up (by linarith)

theorem sweep : Sweep s I c w iw m f x y F b := by
  refine ⟨p.z,by linarith [p.hr],p.rb,fun k => (p.depth k).W,fun k => (p.depth k).V,
    ?_,fun k => (p.depth k).X,fun k => (p.depth k).Y⟩
  rw [max_eq_right (by linarith [p.hb] : 0 ≤ b-1)]
  exact fun k => (p.depth k).M

end Rough

end
end QS.RankMixed.MixedArc
