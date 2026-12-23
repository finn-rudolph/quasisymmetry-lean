module

public import QS.Lib.ClockOrdinaryPoleDivergentPlan


/-! Soundness of the elimination schedule. No pivot with a variable coefficient is ever cancelled. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Divergent

open Eliminate
open Slice.Lift (asPacked)

variable {z : ℕ → ℂ} {rs : Steps} {p : Packed} (h : Inputs z)

include h

theorem reducing (hr : Valid z rs) (hp : Root z p) : Root z (reduce rs p) :=
  ((hp.applyRules hr).applyRules h.base).clean

theorem pushing (hr : Valid z rs) (i : ℕ) (hp : Root z p) : Valid z (push rs i p) :=
  hr.append (Valid.single ((reducing h hr hp).solve [i]))

theorem next_ok (hr : Valid z rs) (j : ℕ) (hj : j ≤ 6) : Valid z (nextOrder rs j) := by
  have t := pushing h hr (index 1 j) ((h.riccati j hj).mul r)
  have t := pushing h t (index 0 j) ((h.q j hj).mul r)
  have t := pushing h t (index 2 j) (h.c j hj)
  have t := pushing h t (modeIndex 19 j) ((h.a₁ j hj).mul r)
  have t := pushing h t (modeIndex 20 j) ((h.b₁ j hj).mul r)
  have t := pushing h t (modeIndex 21 j) ((h.a₂ j hj).mul r)
  exact pushing h t (modeIndex 22 j) ((h.b₂ j hj).mul r)

theorem first_ok : Valid z first :=
  next_ok h (pushing h h.initial 19 ((h.m 0 (by decide)).mul (Packed.prod [r,s,n]))) 1 (by decide)

theorem combo_ok : Root z combo :=
  reducing h (first_ok h)
    ((h.n 1 (by decide)).add ((h.m 1 (by decide)).mul ((Packed.const 8).times r)))

theorem start_ok : Valid z start := by
  have t := pushing h (first_ok h) 26 (((combo_ok h).project h.reality false).mul invN)
  have t := pushing h t 30 (((combo_ok h).project h.reality true).mul (s.times n))
  have t := pushing h t 25 ((h.m 1 (by decide)).mul (s.times n))
  have t := pushing h (next_ok h t 2 (by decide)) 36 ((h.m 2 (by decide)).mul n)
  exact pushing h (next_ok h t 3 (by decide)) 21 ((h.m 3 (by decide)).mul r)

theorem steps_ok : Valid z allSteps :=
  next_ok h (next_ok h (next_ok h (start_ok h) 4 (by decide)) 5 (by decide)) 6 le_rfl

theorem n₂_ok : Root z n₂ :=
  ((reducing h (start_ok h) ((h.n 2 (by decide)).mul (r.times invN.sq))).applyRules h.last).clean

theorem remove_ok (hp : Root z p) : Root z (removeH p) :=
  (hp.applyRule ((n₂_ok h).solve [5,5,6]) 5).clean

theorem w_ok : Root z wRelation := by
  have ht := (reducing h (start_ok h) (h.n 3 le_rfl)).project h.reality true
  exact remove_ok h (((ht.mul (s.times invN)).applyRules (h.base.append h.last)).clean)

theorem m₄_ok : Root z m₄ :=
  ((reducing h (steps_ok h) ((h.m 4 (by decide)).mul invN.sq.sq)).applyRules h.last).clean

theorem eight_ok : Root z degreeEight := by
  have hm : Root z m₅ := ((reducing h (steps_ok h)
    ((h.m 5 (by decide)).mul (Packed.prod [s,invN,invN.sq]))).applyRules h.last).clean
  exact (w_ok h).cross (remove_ok h ((m₄_ok h).cross hm [7])) [5]

theorem eleven_ok : Root z degreeEleven := by
  have hm : Root z m₆ := ((reducing h (steps_ok h)
    ((h.m 6 le_rfl).mul (invN.sq.times invN.sq.sq))).applyRules h.last).clean
  exact (w_ok h).reduceDegree
    (remove_ok h (((m₄_ok h).cross hm [7]).mul (Packed.v 5).sq)) [5] 2

theorem incompatible (hc : absurdity last = true) : False := by
  have hv := (eight_ok h).reduceDegree (eleven_ok h) (List.replicate 8 4) 4
  exact (hv.descend (eight_ok h) 4 7).false_of hc

end Series.Divergent

end

end QS.ClockCurve.Curve.OrdinaryPole
