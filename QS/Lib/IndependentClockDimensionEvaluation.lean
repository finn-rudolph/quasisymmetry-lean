module

public import QS.Lib.IndependentClockDimensionMChecks
public import QS.Lib.IndependentClockDimensionCompact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Evaluate the checked formulas on the scaled orbit. Keep terms
of order at least e² as an explicit multiple in the valuation ring. -/

@[expose] public section

namespace QS.IndependentClock.Pole.Formula

open ActiveClock.Polar ActiveClock.Packed Direction

noncomputable section

variable {R : Type*} [CommRing R] {e : R} {y : ℕ → R}

def Expansion (e z : R) (y : ℕ → R) (p : ActiveClock.Packed) (d : ℕ) :=
  ∃ u, z = val y (layer p d)+e*val y (layer p (d-1))+e^2*u

structure Input (e : R) (y : ℕ → R) : Prop where
  one : y 5 = 1
  norm : 24*((1+y 12^2)*y 43) = 1
  inv : y 0*y 1 = 1
  radial : Expansion e (y 44) y L 2
  angular : Expansion e (y 45) y B 3
  deriv : Expansion e (y 46) y DL 3
  scalar : Expansion e 0 y M 6

theorem main_val (y : ℕ → R) :
    value y principal = Direction.quartic (y 12) (y 40) (y 41) (y 42+2*y 41) := by
  simp [principal,radial,quadratic,mixed,t,a,b,l,s,tb,mul,add,value,Direction.quartic,
    Direction.constant,Direction.coeff,Direction.linear]
  ring

theorem corr_val (y : ℕ → R) :
    value y correction = row (y 12) (y 41) 0 0 0 (y 4) ((y 1)^2*y 2) (y 35)+
      y 40*value y remA+(y 42+2*y 41)*value y remL := by
  simp [correction,rowX,rowN,rowI,t,b,a,x,n,l,s,tb,mul,add,value,row]
  ring

theorem top_val (y : ℕ → R) :
    value y m₀ = value y factor*(48*value y principal+2*value y coeffL*(y 44-value y l₀)+
      48*(y 44-value y l₀)^2+48*y 41*(y 45-value y b₀)+48*y 40*(y 46-value y (u₀ l₀))) := by
  simp [m₀,deltaL,deltaB,deltaU,a,b,mul,add,value]
  ring

theorem next_val (y : ℕ → R) :
    value y m₁ = value y factor*(12*value y correction-value y coeffL*value y l₁-
      24*y 41*value y b₁-24*y 40*value y corrU+(y 44-value y l₀)*value y coeffSub) := by
  simp [m₁,deltaL,a,b,mul,add,value]
  ring

namespace Input

variable (h : Input e y)
include h

theorem guard_val : value y guard = 1 := by
  simpa [guard,gz,g,t,value] using h.norm

theorem err_val : value y err = 0 := by
  simp [err,value,h.guard_val]

theorem unit_val : 2*y 43*y 0^2*(12*value y factor) = 1 := by
  simp [factor,g,t,value]
  calc
    _ = (y 0*y 1)^2*(24*((1+y 12^2)*y 43)) := by ring
    _ = 1 := by rw [h.norm,h.inv]; norm_num

theorem radial_val :
    ∃ P u, y 44-value y l₀ = e*P ∧ 2*(y 44-value y l₀) = e*value y l₁+e^2*u := by
  have h₀ := verified h.one l_checks.1
  have h₁ := verified h.one l_checks.2
  simp [value,h.guard_val] at h₀ h₁
  obtain ⟨u,hu⟩ := h.radial
  change y 44 = val y (layer L 2)+e*val y (layer L 1)+e^2*u at hu
  refine ⟨val y (layer L 1)+e*u,2*u,?_,?_⟩
  · rw [hu,h₀]; ring
  · rw [hu,h₀]; linear_combination e*h₁

theorem angular_val :
    ∃ u, 2*(y 45-value y b₀) = e*value y b₁+e^2*u := by
  have h₀ := verified h.one b_checks.1
  have h₁ := verified h.one b_checks.2
  simp [value,mul,h.guard_val,h.err_val] at h₀ h₁
  obtain ⟨u,hu⟩ := h.angular
  change y 45 = val y (layer B 3)+e*val y (layer B 2)+e^2*u at hu
  refine ⟨2*u,?_⟩
  rw [hu,h₀]
  linear_combination e*h₁

theorem deriv_val :
    ∃ u, 2*(y 46-value y (u₀ l₀)) = e*value y corrU+e^2*u := by
  have h₀ := verified h.one u_checks.1
  have h₁ := verified h.one u_checks.2
  simp [value,h.guard_val] at h₀ h₁
  obtain ⟨u,hu⟩ := h.deriv
  change y 46 = val y (layer DL 3)+e*val y (layer DL 2)+e^2*u at hu
  obtain ⟨P,w,hP,hw⟩ := h.radial_val
  have h₀' : value y (u₀ (.v 44)) = value y (u₀ l₀)+2*(y 44-value y l₀) := by
    simp [u₀,mul,add,value]; ring
  have h₁' : value y (u₁ (.v 44)) = value y (u₁ l₀)+(y 44-value y l₀)*y 4 := by
    simp [u₁,mul,add,x,value]; ring
  have hc : value y corrU = 2*value y l₁+value y (u₁ l₀) := by simp [corrU,value]
  rw [h₁'] at h₁
  refine ⟨2*u+2*w+P*y 4,?_⟩
  rw [hu,h₀,h₀',hc]
  linear_combination e*h₁+2*hw+e*y 4*hP

end Input
end
end QS.IndependentClock.Pole.Formula
