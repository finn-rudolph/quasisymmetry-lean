module

public import QS.Lib.ClockEndBalanceInnerRead
public import QS.Lib.ClockEndBalanceInnerWave
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Compare the even part of M with the second polarization, then
read the variation of the direct third term from N. -/

public section

namespace QS.ClockCurve.Curve.Rates.Band.Fit

open ActiveClock Slice.Lift Cap.Boundary Envelope Coupled

variable {u : Curve} {w : EndPlace u} {f : Grid w} {a x j : ℂ} (h : Fit f a x j)
include h

theorem first_zero {y : Ser} {z : ℂ} (hy : AtValue w y z) :
    f.Has (y*Coupled.first u) 0 0 := by
  apply f.lift
  rw [mul_div_assoc]
  simpa only [mul_zero] using hy.mul h.short_first

theorem amplitude_zero : x = 0 := by
  obtain ⟨b,hb⟩ := h.read leadingM h.m_laws
  rw [Point.masked_value _ _ M_no,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,Cap.scaled_nat] at hb
  let X := env f a x j
  change f.Has (lowerM u) b (m.val X/1048576) at hb
  have he := (hb.add (h.first_zero h.fix.base.coupled.coeffM)).add h.polarM
  rw [exactM] at he
  have ht := he.coeffs.2
  simp only [m,targetM,Form.prod,Form.val,Form.sq,show Slice.Lift.n.val X = u.n from rfl,
    show SlowCase.Linear.U.val X = x from rfl,show J₂.val X = j from rfl] at ht
  push_cast at ht
  apply mul_left_cancel₀ (pow_ne_zero 2 u.nn)
  linear_combination -4*ht/105

theorem solved : a = -j := by linear_combination (h.speed_eq + h.amplitude_zero)/2

open Packed in
theorem n_laws (r : Rule) (hr : r ∈ afterM) : r.Holds (env f a x j) := by
  rcases List.mem_append.mp hr with he|he
  · exact h.laws _ he
  let X := env f a x j
  have hm : r = speedN ∨ r = zeroX := by simpa using he
  rcases hm with rfl|rfl
  · change Gives X (asPacked (neg J₂)) (((1:ℤ):ℂ)*(a*1))
    convert embed X (neg J₂) using 1
    simp [Slice.Lift.neg,Form.val,show J₂.val X = j from rfl,h.solved]
  · change Gives X (asPacked nilSlot) (((1:ℤ):ℂ)*(x*1))
    convert embed X nilSlot using 1
    simp [nilSlot,Form.val,h.amplitude_zero]

theorem lower (hc : Coupled.test = true) (hn : Band.testN = true) :
    ∃ b, f.Has (lowerN u) b (78*Complex.I*u.n^3*j) := by
  obtain ⟨b,hb⟩ := h.read hn h.n_laws
  have ha := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  rw [Point.masked_value _ _ ha,show (4:ℤ) = ((4:ℕ):ℤ) from rfl,Cap.scaled_nat] at hb
  let X := env f a x j
  change f.Has (lowerN u) b (n₃.val X/1048576) at hb
  refine ⟨b,?_⟩
  convert hb using 1
  simp only [n₃,Form.prod,Form.val,Form.cube,Form.sq,show Slice.Lift.n.val X = u.n from rfl,
    show Slice.Lift.J.val X = Complex.I from rfl,show J₂.val X = j from rfl]
  push_cast
  ring

theorem third (hc : Coupled.test = true) (hn : Band.testN = true) :
    ∃ b, f.Has (j₃ u) b (12*Complex.I*u.n^3*j) := by
  obtain ⟨b,hb⟩ := h.lower hc hn
  have he := ((hb.add (h.first_zero h.fix.base.coupled.coeffN)).add h.polarN).neg
  rw [eq_neg_of_add_eq_zero_left (exactN u),neg_neg] at he
  refine ⟨-(b+0+0),?_⟩
  convert he using 1
  ring

end QS.ClockCurve.Curve.Rates.Band.Fit
