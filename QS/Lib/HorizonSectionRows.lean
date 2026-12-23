module

public import QS.Lib.HorizonSectionScale
import Mathlib.Tactic.Ring

/-! The compact equations from the actual packed rows. These are
identities over the field, before passing to any ideal quotient. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open ActiveClock Cert Shell Packed

noncomputable section

def rowL := Scale.scale (Shell.lower Polar.L 1) 2 0 0
def rowB := Scale.scale (Shell.lower Polar.B 2) 3 0 0
def rowT := Scale.scale (Shell.lower Polar.DL 1) 3 1 0
def rowM := Scale.scale (Shell.lower Shell.scalar 3) 4 2 2

-- Evaluate the three pivot rows with all carry and scaling checks.
set_option maxHeartbeats 1500000 in
theorem small_ok : rowL.ok = true ∧ rowB.ok = true ∧ rowT.ok = true := by
  decide +kernel

-- Three rounds of guard reduction followed by the curvature budget
-- and packed carry checks on all 904 terms of the residual.
set_option maxHeartbeats 4000000 in
theorem large_ok : rowM.ok = true := by decide +kernel

structure Rows {T : Type*} [CommRing T] (X : ℕ → T) : Prop where
  L : val X rowL = X 44
  B : val X rowB = X 45
  T' : val X rowT = X 46
  M : val X rowM = 0

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {x X : ℕ → K}

theorem Frame.rows (h : Frame x X) (o : Polar.Orbit x D) : Rows X := by
  have hk := o.model.guard_k
  constructor
  · unfold rowL
    have he := Scale.scale_val h hk 0 0 radial_ok.test
      (by decide : ∀ i ∈ Polar.ratesState, i ∈ Polar.quadState) small_ok.1
    rw [lower_val o.guard _ _ radial_ok.ok, o.L_val Polar.L_ok] at he
    rw [he,h.same 44 (by decide)]
    simp [base,order,cost,Pole.up,Polar.grade]; ring
  · unfold rowB
    have he := Scale.scale_val h hk 0 0 angular_ok.test
      (by decide : ∀ i ∈ Polar.ratesState, i ∈ Polar.quadState) small_ok.2.1
    rw [lower_val o.guard _ _ angular_ok.ok, o.B_val Polar.B_ok] at he
    rw [he,h.same 45 (by decide)]
    simp [base,order,cost,Pole.up,Polar.grade]; ring
  · unfold rowT
    have he := Scale.scale_val h hk 1 0 tangent_ok.test
      (by decide : ∀ i ∈ Polar.pivotState, i ∈ Polar.quadState) small_ok.2.2
    rw [lower_val o.guard _ _ tangent_ok.ok,o.DL_val] at he
    rw [he,h.same 46 (by decide)]
    simp [base,order,cost,Pole.up,Polar.grade]; ring
  have he := Scale.scale_val h hk 2 2 scalar_ok.test (fun _ hi => hi) large_ok
  have hz : val x scalar = 0 :=
    (((show Gives x Polar.M 0 from fun _ => o.M_eq).mul (var x 43))
      (scalar_ok.ok 0 (by decide))).trans (zero_mul _)
  rw [lower_val o.guard _ _ scalar_ok.ok,hz,mul_zero,mul_zero] at he
  exact he

end
end QS.IndependentClock.Horizon.Fiber
