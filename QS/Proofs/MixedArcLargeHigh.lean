module

public import QS.Proofs.MixedArcSweepCap
public import QS.Proofs.MixedArcChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exclusion when y grows faster than w at the generic place. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

variable {s : Rise K} {b r : ℚ}

variable {j g : ℚ}

namespace Comparison

variable (p : Comparison s I c w iw m f x y F b d j g)
include p


theorem above (hb : 1 < b) (hr : s.r ≤ 1/2) (hg : g ≤ b-1) (hs : s.v.Small x (-1/2)) :
    False := by
  let t := (b-1)/2
  have ht : 0 < t := by unfold t;linarith
  have he : b = 1+2*t := by unfold t;ring
  have hx : s.v.Small x (-t) := by
    rcases s.v.cases_small x (-t) with hx|⟨a,hx,ha⟩
    · exact hx
    have hl := hx.lt hs
    have h1 := p.next.bd.small (q := -1+3*a) (by linarith)
    have h2 := ((s.v.num 7680).bound.mul (hx.bound.pow 5)).small (q := -1+3*a)
      (by push_cast;linarith)
    have h3 := (((s.v.real c.e).mul p.hw.bd).mul hx.bound).small (q := -1+3*a) (by linarith)
    have h4 := ((s.v.num 60).mul p.z.s.hw).mul (hx.pow 3)
    refine False.elim (h4.absurd ?_)
    convert (h1.sub h2).sub h3 using 1
    · ring
    · push_cast;ring
  have h1 := p.first.bd.small (q := -b) (by linarith)
  have h2 := ((s.v.num 480).bound.mulS ((hs.mul hs.bound).mul (hx.bound.pow 2))).mono
    (q := -b) (by push_cast; linarith)
  have h3 := (((s.v.num 6).bound.mul p.hw.bd).mulS (hx.mul hx.bound)).mono
    (q := -b) (by linarith)
  have h4 := (((s.v.real c.e).mul p.hw.bd).div (s.v.num 2)).small (q := -b) (by linarith)
  have hu := ((s.v.real_ne p.z.s.sys.he).mul p.z.hy).div (s.v.num 4)
  apply hu.absurd
  convert ((h1.sub h2).sub h3).sub h4 using 1 <;> ring

end Comparison

namespace Large

variable (z : Large v I c w iw m f x y F b)
include z


theorem high (hb : 3/2 ≤ b) : False := by
  obtain ⟨r,p,ht⟩ := z.choose hb
  obtain ⟨h1,h2,h3,h4⟩ := p.drops
  change b ≠ 4*r at h1
  change v.Small x (-r) at h2
  have hr : r=1/2 := by
    rcases ht with hr|he|he|he|he
    · exact hr
    · exact (h1 he).elim
    · exact (he.absurd h2).elim
    · exact (he.absurd h3).elim
    · exact (he.absurd h4).elim
  subst r
  have q : Comparison ⟨v,1/2⟩ I c w iw m f x y F b (1/2-b) 1 (b-1) := by
    have he : b ≤ 4*((1:ℚ)/2) := p.br
    refine ⟨⟨p.sweep,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
    all_goals (try simp only [max_eq_right (by linarith : (0:ℚ) ≤ b-1)]) ; linarith
  exact q.above (by linarith) le_rfl le_rfl (h2.mono (by norm_num))

theorem limit : b ≤ 1 := by
  by_contra! hb
  have ht := lt_of_not_ge (fun h => z.high h)
  have hm : max 0 (b-1) = b-1 := max_eq_right (by linarith)
  have ha := z.initial
  rw [hm] at ha
  have q : Comparison ⟨v,b-1⟩ I c w iw m f x y F b (-1) 1 (b-1) := by
    refine ⟨⟨ha,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
    all_goals (try simp only [hm]) ; linarith
  exact q.above hb (show b-1 ≤ 1/2 by linarith) le_rfl
    (z.hx.small (by rw [hm];linarith))

end Large

end
end QS.RankMixed.MixedArc
