module

public import QS.Lib.ClockPhaseSingle
public import QS.Lib.ClockPhaseRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A bad place and its conjugate determine one real line. If another
bad place lies off that line, the two lines exhaust the degree of K. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

theorem exclude (h : Frame u r L) (hp : Bad u v) {k : ℂ} (ht : Tests u k) : False := by
  obtain ⟨a,ha⟩ := h.point hp
  obtain ⟨j,hj,hx⟩ := ht.localTest v hp
  have p := make_pair h hp hj ha
  apply one_pair h p ha hj (hx.imp_right And.right)
  intro w hw
  by_cases hb : Bad u w
  · obtain ⟨i,hi,_⟩ := ht.localTest w hb
    by_cases hh : w.small (T u a)
    · exact remove_good h hb hi (T_rat u a) (p.simple hw hh)
    obtain ⟨b,hb'⟩ := h.point hb
    exact ((different p (make_pair h hb hi hb') hb' hh).impossible h ht).elim
  exact unchanged h hw (by by_contra he; exact hb ⟨hw,he⟩) (T_rat u a) (T_reg u a w hw)
    (fun hs => hb (p.bad_at hw hs))

end
end QS.ClockCurve.Curve.PhaseTest
