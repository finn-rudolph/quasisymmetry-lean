module

public import QS.Lib.IndependentClockDimensionGuard
public import QS.Lib.AlgLargeTiltChart
public import QS.Lib.AlgLargeTiltZero

/-! Small operations for reading the given rows as checked integer polynomials.
`Gives` is conditional on the carry check. No polynomial is evaluated in a
chart before that check has been discharged. -/

@[expose] public section

namespace QS.LargeTilt.Rows

open ActiveClock ActiveClock.Packed

noncomputable section

def pw (p : Packed) (n : ℕ) : Packed := Nat.rec (const 1) (fun _ q => times q p) n

variable {F : Type} [CommRing F] {x : ℕ → F} {p q : Packed} {a b : F}

theorem power (n : ℕ) (h : Gives x p a) : Gives x (pw p n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero, Int.cast_one] using! num x 1
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem sub (h : Gives x p a) (g : Gives x q b) : Gives x (plus p (neg q)) (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem nat (n : ℕ) [n.AtLeastTwo] : Gives x (const n) (OfNat.ofNat n) := by
  intro h
  rw [num x (n:ℤ) h,Int.cast_natCast]
  rfl

theorem one : Gives x (const 1) 1 := by simpa using num x 1

end
end QS.LargeTilt.Rows
