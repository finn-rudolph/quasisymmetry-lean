module

public import QS.Proofs.AlgFastConicChart

/-! Compact rows for `ParticularAlgebraicity` at T = 1. Use Conic20's lowered rows and
ordinary grading. The coefficient of c only needs its terms below
spin degree two. For pressure the constant in that coefficient and
degrees through two in the principal coefficient suffice. -/

@[expose] public section

namespace QS.Spin.Particular

open ActiveClock ActiveClock.Polar IndependentClock IndependentClock.Shell
  IndependentClock.Pole.Formula Cert

noncomputable section

def linearDegree (m : ℕ) := digit m 4 + digit m 5 + digit m 40
def otherDegree (m : ℕ) := digit m 41 + digit m 42 + digit m 44 + digit m 45 + digit m 46

def cut (p : Packed) (d : ℕ) : Packed :=
  Packed.raw (p.terms.filter fun s => Nat.blt (linearDegree s.2 + 2*otherDegree s.2) d)

open Term

def checks (p : Packed) (f : Term) :=
  Packed.check (p.subst 12 (Packed.const 1)) (pack f)

def radialNext := times (c 36) n
def angularNext := times (c (-2880)) n

theorem radial_check : checks (cut (leading (lower L 1) 1) 2) radialNext = true :=
  by decide +kernel

theorem angular_check : checks (cut (leading (lower Conic20.fullB 2) 2) 2) angularNext = true :=
  by decide +kernel

def pressureTop := times (sq (v 1)) (add [
  times (c 3456) (add [times (c 16) b,times (c (-42)) (sq x),mul [c (-40),x,p],
    mul [c (-52),x,a],times (c 64) (sq p),mul [c (-112),p,a],times (c 128) (sq a)]),
  times (c 428544) (offset 44 Shell.radial)])

def pressureNext := mul [sq (v 1),c (-1285632),n]

-- Check both layers on the lowered corrected M row with its norm factor.
set_option maxHeartbeats 2400000 in
theorem pressure_check :
    checks (cut (leading (lower Conic20.pressure 3) 4) 3) pressureTop = true ∧
    checks (cut (leading (lower Conic20.pressure 3) 3) 1) pressureNext = true :=
  by decide +kernel

end
end QS.Spin.Particular
