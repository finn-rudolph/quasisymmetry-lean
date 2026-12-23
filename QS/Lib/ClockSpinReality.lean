module

public import QS.Lib.ClockSpinTilt
import Mathlib.Tactic.LinearCombination

/-! The real constant terms cancel upon conjugation. The two
remaining Q,C equations in the imaginary parts have nonzero
determinant 129600. -/

public section

namespace QS.ClockCurve.Curve.SpinJet.SlowJet

open ActiveClock
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} {t a b x y z : ℂ}

theorem realY (h : SlowJet w t a b x y z) : conj y = y := by
  let Z := (slow u t a b x y z).env
  have hr := Params.slow_rules (z := slow u t a b x y z) h.hs rfl rfl h.spin
  have hq := h.jet.checked nextQ hr (eqQ _)
  have hc := h.jet.checked nextC hr (eqC _)
  change twoQ.val Z = 0 at hq
  change t * twoC.val Z = 0 at hc
  replace hc := (mul_eq_zero.mp hc).resolve_left h.nt
  have ha : conj a = a := by rw [h.first.1,realV]
  have hb : conj b = b := by rw [h.first.2.1,realU]
  have hx : conj x = x := by rw [h.tilt_next.1,realX]
  have h₁ : conj (twoQRest.val Z) = twoQRest.val Z := by
    simp only [twoQRest,Form.sum,Form.prod,Form.sq,Form.val,
      show n.val Z = u.n from rfl,show U.val Z = b from rfl,show V.val Z = a from rfl,
      show W.val Z = u.W from rfl,show d.val Z = u.d₀ from rfl,
      show A.val Z = (u.d.profiles.b 2 0:ℂ) from rfl,
      map_add,map_mul,map_intCast,ha,hb,u.n_conj,realD,realW,Complex.conj_ofReal]
  have h₂ : conj (twoCRest.val Z) = twoCRest.val Z := by
    simp only [twoCRest,Form.sum,Form.prod,Form.sq,Form.val,
      show n.val Z = u.n from rfl,show U.val Z = b from rfl,show V.val Z = a from rfl,
      show W.val Z = u.W from rfl,show d.val Z = u.d₀ from rfl,
      show A.val Z = (u.d.profiles.b 2 0:ℂ) from rfl,
      show G.val Z = (u.d.profiles.b 1 2:ℂ) from rfl,
      map_add,map_mul,map_intCast,ha,hb,u.n_conj,realD,realW,Complex.conj_ofReal]
  simp only [twoQ,twoC,Form.sum,Form.prod,Form.val,show l.val Z = x from rfl,
    show d.val Z = u.d₀ from rfl,show T.val Z = y from rfl,
    show M.val Z = z from rfl] at hq hc
  have hq' := congrArg (starRingEnd ℂ) hq
  have hc' := congrArg (starRingEnd ℂ) hc
  simp only [map_zero,map_add,map_mul,map_intCast,h₁,h₂,hx,realD] at hq' hc'
  push_cast at hq hc hq' hc'
  linear_combination (3120*(hq-hq')+720*(hc-hc'))/129600

end QS.ClockCurve.Curve.SpinJet.SlowJet
