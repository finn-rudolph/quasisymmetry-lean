module

public import QS.Lib.LargeTiltRowsCode
import Mathlib.Tactic.Ring

/-! Read the three section polynomials from the shared frame. Slot 50
is d. The h and w terms of pressure are kept separate. -/

@[expose] public section

namespace QS.LargeTilt.Rows

open ActiveClock ActiveClock.Packed

noncomputable section

def point {F : Type} (x : ℕ → F) : Frame F :=
  ⟨x 5,x 12,x 40,x 41,x 42,x 6,x 7,x 9⟩

def radial : {p : Packed // ∀ {F : Type} [CommRing F] (x : ℕ → F),
    Gives x p ((point x).radial (x 50))} := by
  apply Subtype.mk
  intro F _ x
  simp only [point,Frame.radial]
  repeat' first
    | apply Gives.add | apply sub | apply Gives.mul | apply nat | apply var

def spin : {p : Packed // ∀ {F : Type} [CommRing F] (x : ℕ → F),
    Gives x p ((point x).spin (x 50))} := by
  apply Subtype.mk
  intro F _ x
  simp only [point,Frame.spin]
  repeat' first
    | apply Gives.add | apply sub | apply Gives.mul | apply power | apply Gives.neg | apply nat
    | apply var

-- Infer the packed form of the entire section pressure polynomial.
set_option maxHeartbeats 2400000 in
def pressure : {p : Packed // ∀ {F : Type} [CommRing F] (x : ℕ → F),
    Gives x p ((point x).pressure (x 50) 0 0)} := by
  apply Subtype.mk
  intro F _ x
  simp only [point,Frame.pressure,mul_zero,add_zero,sub_zero]
  repeat' first
    | apply Gives.add | apply sub | apply Gives.mul | apply power | apply Gives.neg | apply nat
    | apply var

end
end QS.LargeTilt.Rows
