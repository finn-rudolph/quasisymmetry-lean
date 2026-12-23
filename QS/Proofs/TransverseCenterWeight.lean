module

public import QS.Proofs.TransverseCenterScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Bidegrees before substituting the Laurent germ. The weight records
one occurrence of K separately, so a degree-three term in C with no
K still maps into the boundary ideal. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open Projective

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

inductive Weight (z : Jet F) : ℕ → ℕ → F → Prop
  | tilt : Weight z 1 0 z.X
  | p : Weight z 1 0 z.p
  | t : Weight z 1 0 z.T
  | alpha : Weight z 1 0 (Projective.radial z)
  | beta : Weight z 1 0 (angular z)
  | gamma : Weight z 2 0 (second z)
  | da : Weight z 2 0 (z.D (Projective.radial z))
  | k : Weight z 0 1 z.K
  | r : Weight z 0 0 z.r
  | real (r : ℝ) : Weight z 0 0 (algebraMap ℝ F r)
  | mul {n k m j : ℕ} {v w : F} :
      Weight z n k v → Weight z m j w → Weight z (n+m) (k+j) (v*w)
  | pow {n k : ℕ} {v : F} :
      Weight z n k v → ∀ d : ℕ, Weight z (n*d) (k*d) (v^d)
  | frac {n k : ℕ} {v : F} :
      Weight z n k v → ∀ (d : ℕ) [d.AtLeastTwo], Weight z n k (v/OfNat.ofNat d)
  | minus {n k : ℕ} {v : F} : Weight z n k v → Weight z n k (-v)

theorem Weight.num {z : Jet F} (n : ℕ) [n.AtLeastTwo] : Weight z 0 0 (OfNat.ofNat n) := by
  simpa only [map_ofNat] using Weight.real (z := z) (OfNat.ofNat n)

theorem Weight.one {z : Jet F} : Weight z 0 0 1 := by
  simpa only [map_one] using Weight.real (z := z) 1

inductive Strict (z : Jet F) (n k : ℕ) : F → Prop
  | add {v w : F} : Strict z n k v → Strict z n k w → Strict z n k (v+w)
  | sub {v w : F} : Strict z n k v → Strict z n k w → Strict z n k (v-w)
  | term {v : F} {i j : ℕ} : Weight z i j v → i ≤ n → j ≤ k → (i < n ∨ j < k) → Strict z n k v

section

variable [CharZero LField] {z : Jet LField} (u : Signed z)

theorem Weight.bound (h : Correct z)
    (a : u.Bound 2 0 (z.D (Projective.radial z))) {n k : ℕ} {v : LField}
    (hv : Weight z n k v) : u.Bound n k v := by
  induction hv with
  | tilt => exact Signed.Bound.tilt u
  | p => exact Signed.Bound.p u
  | t => exact Signed.Bound.t u
  | alpha => exact Signed.Bound.alpha u
  | beta => exact Signed.Bound.beta u
  | gamma => exact Signed.Bound.gamma u
  | da => exact a
  | k => exact Signed.Bound.K u h
  | r => exact Signed.Bound.base (u.rm h)
  | real r => exact Signed.Bound.real u r
  | mul _ _ ih jh => exact ih.mul jh
  | pow _ d ih => exact ih.pow d
  | frac _ d ih => exact ih.frac d
  | minus _ ih => exact ih.minus

theorem Strict.small (h : Correct z)
    (a : u.Bound 2 0 (z.D (Projective.radial z))) {n k : ℕ} {v : LField}
    (hv : Strict z n k v) : u.Small (Signed.c z^n*Signed.l z^k*v) := by
  induction hv with
  | term e hi hj ht => exact (e.bound u h a).drop hi hj ht
  | add _ _ ih jh => rw [mul_add]; exact ih.add jh
  | sub _ _ ih jh => rw [mul_sub]; exact ih.sub jh

end

namespace Signed

variable {z : Jet F}
def sK (z : Jet F) :=
  18*Tilt.d z*z.T*z.X^2 - 132*z.T*z.X*z.p - 6*z.X*z.D z.T +
    48*z.p^2*z.T + 12*z.p*z.D z.T + 48*z.D z.p*z.T - 6*z.D (z.D z.T)

def sTop (z : Jet F) :=
  12*(angularError z-radialError z*(4*z.T-2*angular z))

/-- Terms of degree two which are multiplied by G. -/
def sLow (z : Jet F) :=
  let x := z.X
  let p := z.p
  let t := z.T
  let a := Projective.radial z
  let b := angular z
  12*(radialError z*(2*algebraMap ℝ F z.c.I + algebraMap ℝ F z.c.P + 29*z.r/6) +
    (z.r*(54*x^2 + 137*x*a/2 - 103*x*p/2 - 2*a^2 - 21*a*p
      - 2*b^2 - 7*b*t + 26*p^2 - 22*t^2) - algebraMap ℝ F z.c.I*(10*x^2 + 16*x*a)))

-- Expand the quadratic correction in the polar acceleration variables.
set_option maxHeartbeats 1500000 in
theorem s_low (z : Jet F) : Strict z 3 0 (sLow z) := by
  simp only [sLow,radialError,principalA]
  ring_nf
  repeat' first | apply Strict.add | apply Strict.sub
  all_goals apply Strict.term
  all_goals
    repeat' first
    | apply Weight.mul | apply Weight.pow | apply Weight.frac | apply Weight.minus
    | apply Weight.num | apply Weight.real
    | exact Weight.tilt | exact Weight.p | exact Weight.t
    | exact Weight.alpha | exact Weight.beta | exact Weight.da | exact Weight.r | exact Weight.one | decide

set_option maxRecDepth 8192 in
-- Substitute the three Cartesian derivatives in the full corrected C row.
set_option maxHeartbeats 10000000 in
theorem s_tail (h : Correct z) :
    Strict z 3 1 (24*z.C + z.G*(sTop z - sLow z) - z.K*sK z) := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  simp only [Jet.C,sK,Tilt.d]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht]
  simp only [Jet.G,Projective.radial₂,angular₂,Projective.radial₃,angular₃,radialError,angularError,
    principalA,rate,sTop,sLow]
  ring_nf
  repeat' first | apply Strict.add | apply Strict.sub
  all_goals apply Strict.term
  all_goals
    repeat' first
    | apply Weight.mul | apply Weight.pow | apply Weight.frac | apply Weight.minus
    | apply Weight.num | apply Weight.real
    | exact Weight.tilt | exact Weight.p | exact Weight.t
    | exact Weight.alpha | exact Weight.beta | exact Weight.gamma
    | exact Weight.da | exact Weight.r | exact Weight.k | exact Weight.one | decide

end Signed

end
end QS.RankTransverse.V.Fast.Angle
