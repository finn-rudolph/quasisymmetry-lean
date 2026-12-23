module

public import QS.Lib.ClockZeroPlaceBand
public import QS.Lib.ClockZeroPlaceExceptional
public import QS.Lib.ClockZeroPlaceResidue
public import QS.Lib.ClockZeroPlaceSlowLast
public import QS.Lib.ClockCurveExclusionOrdBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ordinary zeros of curvature

The comparison is simultaneous for the two oscillator systems.
The sole alternative to ZeroOrd requires the first pair and the
profile d₀ = 33/16. The strong and weak choices in ZeroOrd remain
distinct, including the weak choice at vanishing spin residue.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace

noncomputable section

def Outcome (u : Curve) (v : Place) :=
  (∃ j, ZeroOrd u v j) ∨
    (u.K*u.p ∈ v.reg ∧ u.A ∈ v.reg ∧ u.G ∈ v.reg ∧ u.IrregularAt v)

variable {u : Curve} {v : Place} {j : ℂ}

theorem finite (h : Outcome u v) (ha : ¬u.present 1 1) : ∃ j, ZeroOrd u v j :=
  h.resolve_right fun he => ha he.2.2.2.1

theorem first (h : Outcome u v) :
    u.K*u.p ∈ v.reg ∧ u.A ∈ v.reg ∧ u.G ∈ v.reg ∧ (u.F ∈ v.reg ∨ u.IrregularAt v) := by
  rcases h with ⟨j,h⟩|⟨hp,ha,hg,hi⟩
  · have hx := v.reg.add_mem (v.reg.mul_mem h.low.regular h.tilt) (v.const (j*u.n))
    rw [shift,mul_sub,mul_div_cancel₀ _ u.nK,sub_add_cancel] at hx
    exact ⟨h.scaled,v.div_const hx _,h.norm,Or.inl h.mean⟩
  exact ⟨hp,ha,hg,Or.inr hi⟩

theorem Root.slow (h : Root u v j j 1) (w : Local u v) (ho : w.θ ≤ v.o u.K) :
    SlowRoot w j := by
  refine ⟨h.sign,ho.lt_of_ne ?_,shift_small h.tilt⟩
  intro he
  have hp := h.rate.sub h.tilt
  rw [u.pn,add_mul,add_sub_cancel_right,mul_one,sub_self] at hp
  have hm : -(w.m:ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast w.mpos.ne')
  obtain ⟨hn,hh⟩ := unit_scaled w.tP hm
  rw [w.ot] at hh
  linarith [ord_add hn u.nK (At.zero.mp hp)]

theorem slow_case (h : Root u v j j 1) (w : Local u v) (ho : w.θ ≤ v.o u.K)
    (ch : Code.Slow.Checks) : Outcome u v := by
  have hs := h.slow w ho
  have hq := hs.regular ch
  have hp : u.K*u.p ∈ v.reg := by rw [mul_comm]; exact h.rate.reg
  by_cases ht : u.shift j ∈ v.reg
  · exact Or.inl ⟨j,w.hk,h.sign,ht,hp,Or.inl hq⟩
  have hx : u.A ∈ v.reg := v.div_const (by rw [mul_comm]; exact h.tilt.reg) _
  refine Or.inr ⟨hp,hx,?_,hs.irregular ch ht⟩
  rw [PhaseTest.norm_id u h.sign]
  have hy : u.K*u.Y ∈ v.reg := by rw [mul_comm]; exact h.spin.reg
  have hh := v.reg.mul_mem hq (v.reg.add_mem hp (v.reg.mul_mem (v.const j) hy))
  change PhaseTest.q u j/u.K*(u.K*u.p+c j*(u.K*u.Y)) ∈ v.reg at hh
  rw [mul_left_comm (c j),← mul_add,← mul_assoc,div_mul_cancel₀ _ u.nK] at hh
  exact hh

theorem classify (w : Local u v) (ci : Initial) (cl : Loss) (cc : Fast.Checks)
    (cs : Second.verified = true) (cb : Small.Checks) (cd : Small.Disk.check = true)
    (cx : Code.Slow.Checks) (h42 : Cert.eval u.diskVars Quartic.row42 = 0) : Outcome u v := by
  have ho := w.normal ci cc
  obtain ⟨j,x,b,h,hx⟩ := w.roots ci ho
  by_cases hb : b = 0
  · subst b
    have hq := h.quiet hx
    rcases hq.classify w ho cb with hz|hh
    · exact Or.inl ⟨x,hz⟩
    exact (hh.impossible w ho cb cc cd h42).elim
  by_cases hn : b = 1
  · subst b
    have he : x = j := by rcases hx with rfl|rfl <;> ring
    subst x
    exact slow_case h w ho cx
  obtain ⟨e,he⟩ := h.leading hb hn hx
  rcases he.side with rfl|rfl
  · exact Or.inl ⟨j,first_ordinary w cl ho he⟩
  exact (second_impossible w cl cc cs ho he).elim

end

end QS.ClockCurve.Curve.ZeroPlace
