module

public import QS.Proofs.MixedArcLargeHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The last possible ratio of y to w at the generic place is −2. In particular x vanishes. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

variable {s : Rise K} {b r : ℚ}

namespace Large

variable (z : Large v I c w iw m f x y F b)
include z


theorem low : Comparison ⟨v,0⟩ I c w iw m f x y F b (1-2*b) 1 (2-2*b) := by
  have hb := z.limit
  have ht := z.half
  have hm : max 0 (b-1) = 0 := max_eq_left (by linarith)
  have ha := z.initial
  rw [hm] at ha
  refine ⟨⟨ha,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals (try simp only [hm]) ; linarith

theorem bounded : v.Bound x 0 := by
  simpa only [max_eq_left (by linarith [z.limit] : b-1 ≤ 0),neg_zero] using z.hx

theorem vanish : v.Small x 0 := by
  have ht := z.half
  have h1 := z.low.last.bd.small (q := -1) (by dsimp;linarith)
  have h2 := ((((v.num 6).bound.mul z.bounded).mul z.low.next.bd).small
    (q := -1) (by dsimp;linarith))
  have h3 := ((v.num 107520).bound.mul (z.bounded.pow 6)).small (q := -1) (by norm_num)
  have h4 : v.Small (480*w*x^4) (-1) := by
    convert (h1.sub h2).sub h3 using 1
    ring
  rcases z.bounded.cases with hx|hx
  · exact hx
  have hh := ((v.num 480).mul z.s.hw).mul (hx.pow 4)
  exact (hh.absurd (by simpa using h4)).elim

theorem ratio : v.Small (y+2*w) (-1) := by
  have h1 := z.low.first.bd.small (q := -1) (by linarith [z.half])
  have h2 := ((v.num 480).bound.mul (z.bounded.pow 4)).small (q := -1) (by norm_num)
  have h3 := (((v.num 6).bound.mul z.s.hw.bound).mulS (z.vanish.mul z.bounded)).mono
    (q := -1) (by norm_num)
  have h4 : v.Small (algebraMap ℝ K c.e*(y+2*w)) (-1) := by
    convert (((v.num 4).bound.mulS ((h1.sub h2).sub h3)).mono (q := -1) (by norm_num)) using 1
    ring
  exact (h4.cancel (v.real_ne z.s.sys.he)).mono (by norm_num)

theorem degree : b=1 := by
  have hy : v.Exact y (-1) := by
    have hh := ((v.num 2).mul z.s.hw).neg
    rw [zero_add] at hh
    apply hh.of_diff
    simpa using z.ratio
  linarith [hy.eq z.hy]

end Large

end
end QS.RankMixed.MixedArc
