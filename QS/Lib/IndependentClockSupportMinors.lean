module

public import QS.Lib.IndependentClockSupportLinear
public import QS.Lib.IndependentClockExclusionSpeeds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Matrix tests at arbitrary rate S. Keep the integer rows, the absolute spin variation and the
shifted pressure r. The latter cancels from the QM determinant. -/

@[expose] public section

namespace QS.ClockExclusion.Support.Core

noncomputable section

variable {K : Type*} [Field K]

def qu (g S : K) := 2*S + g*(8*S-24) - 6
def qv (R S : K) := -16*R*S + 48*R + 8*S^2 - 20*S - 12
def cu (R g S : K) := -108*R + 42*S + g*(96*S-444) - 30
def cv (R g S : K) :=
  54*R^2 - 78*R - 6*S^2 + 6*S + g*(-192*R*S+900*R+96*S^2-396*S-252) + 24
def mu (R g S r : K) :=
  -72*R + g^2*(-1152*R+1392*S-4824) + g*(-1224*R+384*S-72*r-96) - 18*r + 84
def mv (R g S r : K) :=
  1224*R^2 - 144*R*S + 144*R*r - 2328*R - 36*S^2 - 72*S*r + 276*S +
  g*(2304*R^2-3936*R*S+9216*R+1488*S^2-4608*S-2280) - 36*r + 840

def qc (R g S : K) := qu g S * cv R g S - g*qv R S * cu R g S
def qm (R g S r : K) := qu g S * mv R g S r - qv R S * mu R g S r

def v₁ (R T S u v : K) := (S-R)*v + T*u
def v₂ (R T S u v : K) := (S-R)*v₁ R T S u v - R*T*u

variable {R T S u v E r : K}

structure Kernel (R T S r u v : K) : Prop where
  q : qu (T^2) S*u + T*qv R S*v = 0
  curl : T*cu R (T^2) S*u + cv R (T^2) S*v = 0
  m : mu R (T^2) S r*u + T*mv R (T^2) S r*v = 0

theorem kernel_of_rows (he : 2*E-1+2*R-2*T^2+8*R*T^2 = 0)
    (hq : dq (1-R) (T^2) (T*(-R*T)) u (S*u) (2*T*v)
      (T*v₁ R T S u v + -R*T*v) (T*v₂ R T S u v + R^2*T*v)
      (2*(-R*T)*v₁ R T S u v) = 0)
    (hc : dc E (1-R) 0 T (-R*T) (R^2*T) u (S*u) v (v₁ R T S u v) (v₂ R T S u v) = 0)
    (hm : dm E r (1-R) 0 (T^2) (T*(-R*T)) (T*(R^2*T)) ((-R*T)^2) u (S*u) (2*T*v)
      (T*v₁ R T S u v + -R*T*v) (T*v₂ R T S u v + R^2*T*v)
      (2*(-R*T)*v₁ R T S u v) = 0) : Kernel R T S r u v := by
  unfold dq v₂ v₁ at hq
  unfold dc v₂ v₁ at hc
  unfold dm v₂ v₁ at hm
  constructor
  · unfold qu qv
    linear_combination hq
  · unfold cu cv
    linear_combination hc - 54*v*he
  unfold mu mv
  linear_combination hm - 1260*T*v*he

private theorem det {a b d e : K} (h : u ≠ 0 ∨ v ≠ 0)
    (h₁ : a*u+b*v = 0) (h₂ : d*u+e*v = 0) : a*e-b*d = 0 := by
  rcases h with hu|hv
  · apply mul_right_cancel₀ hu
    linear_combination e*h₁-b*h₂
  apply mul_right_cancel₀ hv
  linear_combination a*h₂-d*h₁

theorem Kernel.minors (h : Kernel R T S r u v) (hn : u ≠ 0 ∨ v ≠ 0) :
    qc R (T^2) S = 0 ∧ (T ≠ 0 → qm R (T^2) S r = 0) := by
  constructor
  · unfold qc
    linear_combination det hn h.q h.curl
  intro ht
  apply mul_left_cancel₀ ht
  unfold qm
  linear_combination det hn h.q h.m

theorem qc_full (g S : K) :
    qc 1 g S = -12*(S-3)*(12*g^2 + Rank.B S*g + Rank.C S) := by
  unfold qc qu qv cu cv Rank.B Rank.C
  ring

theorem qm_full (g S r : K) :
    qm 1 g S r = 24*(S-3)*(Rank.D S*g^2 + Rank.E S*g + Rank.F S) := by
  unfold qm qu qv mu mv Rank.D Rank.E Rank.F
  ring

variable [CharZero K]

theorem qc_half (S : K) : qc (1/2) 0 S = -3*(S-3)*(2*S-1)^2 := by
  unfold qc qu qv cu cv
  ring

theorem qc_thirds (S : K) : qc (2/3) (-1) S = 12*(S-3)*(15*S^2-7*S-14) := by
  unfold qc qu qv cu cv
  ring

theorem qm_thirds (S r : K) : qm (2/3) (-1) S r = 24*(S-3)*(45*S^2-25*S-26) := by
  unfold qm qu qv mu mv
  ring

theorem qc_last (S : K) : qc (7/16) (1/32) S = (-9/128)*(S-3)*((16*S-9)*(16*S+3)) := by
  unfold qc qu qv cu cv
  ring

theorem qm_last (S r : K) : qm (7/16) (1/32) S r = (-9/64)*(S-3)*(592*S^2+1040*S-2577) := by
  unfold qm qu qv mu mv
  ring

end
end QS.ClockExclusion.Support.Core
