module

public import QS.Proofs.TransversePolarJets
import Mathlib.Tactic.Ring

/-! The two nontrivial tangent rows at F. Center the unscaled variables
before collecting terms. Powers of p count towards the pole bound and
each of X, T, α-p, β, Dβ, K+4p² and Dα-p² gives one extra vanishing.
This checks both rows directly on the corrected V expressions. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open Projective

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] {z : Jet F}

def a₀ (z : Jet F) := radial z - z.p
def k₀ (z : Jet F) := z.K + 4*z.p^2
def e₀ (z : Jet F) := z.D (radial z) - z.p^2

variable {extra : Prop}

inductive Factor (z : Jet F) (extra : Prop) : ℕ → ℕ → F → Prop
  | x : Factor z extra 1 1 z.X
  | p : Factor z extra 1 0 z.p
  | t : Factor z extra 1 1 z.T
  | a : Factor z extra 1 1 (a₀ z)
  | b : Factor z extra 1 1 (angular z)
  | s : Factor z extra 2 1 (second z)
  | k : Factor z extra 2 1 (k₀ z)
  | e : extra → Factor z extra 2 1 (e₀ z)
  | r : Factor z extra 0 2 z.r
  | real (r : ℝ) : Factor z extra 0 0 (algebraMap ℝ F r)
  | mul {n k m j : ℕ} {v w : F} :
      Factor z extra n k v → Factor z extra m j w → Factor z extra (n+m) (k+j) (v*w)
  | pow {n k : ℕ} {v : F} :
      Factor z extra n k v → ∀ d : ℕ, Factor z extra (n*d) (k*d) (v^d)
  | frac {n k : ℕ} {v : F} :
      Factor z extra n k v → ∀ (d : ℕ) [d.AtLeastTwo], Factor z extra n k (v/OfNat.ofNat d)
  | minus {n k : ℕ} {v : F} : Factor z extra n k v → Factor z extra n k (-v)

theorem Factor.num (n : ℕ) [n.AtLeastTwo] : Factor z extra 0 0 (OfNat.ofNat n) := by
  simpa only [map_ofNat] using Factor.real (z := z) (OfNat.ofNat n)

theorem Factor.one : Factor z extra 0 0 1 := by
  simpa only [map_one] using Factor.real (z := z) 1

inductive Remainder (z : Jet F) (extra : Prop) (n : ℕ) : F → Prop
  | add {v w : F} : Remainder z extra n v → Remainder z extra n w → Remainder z extra n (v+w)
  | sub {v w : F} : Remainder z extra n v → Remainder z extra n w → Remainder z extra n (v-w)
  | term {v : F} {i j : ℕ} : Factor z extra i j v → i ≤ n → n-i+j ≥ 2 → Remainder z extra n v

def firstQ (z : Jet F) :=
  4*e₀ z+8*z.p*z.X+4*z.p*a₀ z+k₀ z
def firstC (z : Jet F) :=
  z.D (second z)+12*z.p^2*z.T+12*z.p^2*angular z+5*z.p*second z

variable [CharZero F]

-- Collect the weighted radial equation after substituting its two jets.
set_option maxHeartbeats 2000000 in
theorem radial_row (h : Correct z) :
    Remainder z False 4 (3*z.Q - 2*z.G*firstQ z) := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  rw [Jet.Q,hp₂,ht₂,hp,ht,firstQ,Jet.G]
  simp only [radial₂,angular₂,show z.D (radial z) = e₀ z + z.p^2 by simp [e₀]]
  simp only [show radial z = a₀ z + z.p by simp [a₀],
    show z.K = k₀ z - 4*z.p^2 by simp [k₀]]
  ring_nf
  repeat' first | apply Remainder.add | apply Remainder.sub
  all_goals apply Remainder.term
  all_goals
    repeat' first
    | apply Factor.mul | apply Factor.pow | apply Factor.minus
    | apply Factor.num | apply Factor.real
    | exact Factor.x | exact Factor.p | exact Factor.t | exact Factor.a | exact Factor.b
    | exact Factor.k | exact Factor.r | decide

set_option maxRecDepth 8192 in
-- Collect the full third-order angular row, including the terms with K.
set_option maxHeartbeats 12000000 in
theorem angular_row (h : Correct z) :
    Remainder z True 5 (z.C + z.G*firstC z) := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  simp only [Jet.C]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht,firstC,Jet.G]
  simp only [radial₂,angular₂,radial₃,angular₃,
    show z.D (radial z) = e₀ z + z.p^2 by simp [e₀]]
  simp only [show radial z = a₀ z + z.p by simp [a₀],
    show z.K = k₀ z - 4*z.p^2 by simp [k₀]]
  ring_nf
  repeat' first | apply Remainder.add | apply Remainder.sub
  all_goals apply Remainder.term
  all_goals
    repeat' first
    | apply Factor.mul | apply Factor.pow | apply Factor.frac | apply Factor.minus
    | apply Factor.num | apply Factor.real
    | exact Factor.x | exact Factor.p | exact Factor.t | exact Factor.a | exact Factor.b
    | exact Factor.s | exact Factor.k | exact Factor.r | exact Factor.e True.intro | exact Factor.one | decide

end
end QS.RankTransverse.V.Fast.Grading
