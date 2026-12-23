module

public import QS.Lib.IndependentClockExclusionFibreRows

/-! Explicit powers of H in the four equations, before specializing either
place. The three counts refer to the first, second and both cubic harmonics.
The table concerns the free jets. There are no mixed oscillator products. -/

@[expose] public section

namespace QS.ClockExclusion.Harmonic

open Cert RowLift PressurePlace.Face

noncomputable section

def first (m : ℕ) := digit m 19 + digit m 20
def second (m : ℕ) := digit m 21 + digit m 22
def third (m : ℕ) := digit m 23 + digit m 24

def loss (d : ℤ) (m : ℕ) := d - deg Edge.base.w m

/-- Each case specifies a row's permitted oscillator counts and explicit
power h of H. The unforced part has nonnegative powers throughout. -/
abbrev shape (cap one : ℤ) (h : ℤ) (a b c : ℕ) : Prop :=
  (a = 0 ∧ b = 0 ∧ c = 0 ∧ 0 ≤ h) ∨
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ one ≤ h) ∨
  (a = 2 ∧ b = 0 ∧ c = 0 ∧ one = 1 ∧ h = 4) ∨
  (a = 0 ∧ b = 1 ∧ c = 0 ∧ (one = 1 ∧ 2 ≤ h ∨ cap = 3 ∧ h = 3)) ∨
  (a = 0 ∧ b = 0 ∧ c = 1 ∧ cap = 4 ∧ h = 4)


def Support (cap one : ℤ) (p : CPoly) : Prop :=
  ∀ v ∈ p, shape cap one (loss cap v.2) (first v.2) (second v.2) (third v.2)

private theorem checked {cap one : ℤ} {p : CPoly}
    (h : p.all (fun v => decide
      (shape cap one (loss cap v.2) (first v.2) (second v.2) (third v.2))) = true) :
    Support cap one p := by
  simpa only [List.all_eq_true,decide_eq_true_eq,Support] using h

theorem q_support : Support 2 2 jet_Q2_0 := checked (by decide +kernel)
theorem c_support : Support 3 2 jet_C_0 := checked (by decide +kernel)
theorem m_support : Support 2 1 jet_M_0 := checked (by decide +kernel)
theorem n_support : Support 4 1 jet_N_0 := checked (by decide +kernel)

end
end QS.ClockExclusion.Harmonic
